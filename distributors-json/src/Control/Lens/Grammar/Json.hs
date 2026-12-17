{-# LANGUAGE OverloadedStrings, RequiredTypeArguments #-}

{- |
Module      : Control.Lens.Grammar.Json
Description : JSON grammars, compatible with aeson & typed in TypeScript
Copyright   : (C) 2026 - Eitan Chatav
License     : BSD-style (see the file LICENSE)
Maintainer  : Eitan Chatav <eitan.chatav@gmail.com>
Stability   : provisional
Portability : non-portable

A `Json` grammar of a type parses, prints & encodes its JSON,
compatibly with @aeson@, & types it in TypeScript, all at once.

= Deriving

A `GHC.Generic` type derives its grammar, by @aeson@'s default options.

>>> :{
data Person = Person {name :: Text, age :: Int, email :: Maybe Text}
  deriving stock (Show, Generic)
  deriving anyclass Json
:}

>>> LByteString.putStrLn (encodingToLazyByteString (jsonEncode (Person "Ada" 36 Nothing)))
{"name":"Ada","age":36,"email":null}
>>> jsonDecode @Person "{\"name\":\"Ada\",\"age\":36}"
Right (Person {name = "Ada", age = 36, email = Nothing})

Failures are located, & name what they expected.

>>> either explain show (jsonDecode @Person "{\"name\":\"Ada\",\"age\":\"36\"}")
"Error in $.age: expected Int, but found \"36\""

= @aeson@

t'ViaJson' derives @aeson@'s instances, & `jsonGeneric` takes
@aeson@'s `Aeson.Options`.

>>> :{
data Pet = Cat | Dog
  deriving stock (Show, Generic)
  deriving (Aeson.ToJSON, Aeson.FromJSON) via ViaJson Pet
instance Json Pet where
  json = jsonGeneric Aeson.defaultOptions {Aeson.constructorTagModifier = map toLower}
:}

>>> Aeson.encode [Cat, Dog]
"[\"cat\",\"dog\"]"

= Grammars

A grammar is written once, with the combinators of `JsonVal`,
`JsonObj`, `JsonTup` & `JsonStr`, & `jsonTyped` names its type.

>>> :{
data Point = Point Double Double
  deriving stock Show
instance Json Point where
  json = jsonTyped $ iso (\(Point x y) -> (x, y)) (uncurry Point)
    >~ jsonObject ("x" !: json >*< "y" ?: json != 0)
:}

>>> jsonDecode @Point "{\"x\":1}"
Right (Point 1.0 0.0)
>>> jsonPrint (Point 1 0)
Object (fromList [("x",Number 1.0)])

A tuple is an array of elements, & a sum is the alternative grammars
of its constructors, here tagged by string literals.

>>> :{
data Shape = Circle Double | Rectangle Double Double
  deriving stock Show
_Circle :: Prism' Shape Double
_Circle = prism' Circle (\case Circle r -> Just r; _ -> Nothing)
_Rectangle :: Prism' Shape (Double, Double)
_Rectangle = prism' (uncurry Rectangle) (\case Rectangle w h -> Just (w, h); _ -> Nothing)
instance Json Shape where
  json = jsonTyped $ orP
    [ _Circle >? jsonObject ("kind" !: "circle" >* "radius" !: json)
    , _Rectangle >? jsonObject ("kind" !: "rectangle" >* "size" !: jsonTuple (jsonElem json >*< jsonElem json))
    ]
:}

>>> LByteString.putStrLn (encodingToLazyByteString (jsonEncode [Circle 1, Rectangle 2 3]))
[{"kind":"circle","radius":1.0},{"kind":"rectangle","size":[2.0,3.0]}]

= Types

`jsonTsPut` puts the TypeScript declarations of types' JSON,
which `jsonTsDeclarations` declares, by "Control.Lens.Grammar.TypeScript",
& `jsonType` types.

>>> jsonTsPut (type '[Person, Point, Shape]) stdout
export type Double = number | null | "+inf" | "-inf";
export type Int = number;
export type Person = { name: string; age: Int; email?: null | string };
export type Point = { x: Double; y?: Double };
export type Shape = { kind: "circle"; radius: Double } | { kind: "rectangle"; size: [Double, Double] };
-}

module Control.Lens.Grammar.Json
  ( -- * Json
    Json (..)
  , jsonGeneric
  , jsonParse
  , jsonDecode
  , jsonPrint
  , jsonErrorPrint
  , jsonEncode
  , jsonErrorEncode
  , ViaJson (..)
    -- * Grammar
  , JsonVal (..), jsonTyped
  , JsonObj (..), (!=)
  , JsonTup (..)
  , JsonStr (..), jsonEnum
    -- * Types
  , jsonType
  , jsonTsDeclarations
  , jsonTsPut
  , JsonType (..)
  , JsonElements (..)
  , JsonProperty (..)
    -- * Errors
  , JsonError (..)
  , JsonErrorSort (..)
  , jsonErrorMessage
  ) where

import Control.Applicative
import Control.Lens
import Control.Lens.Grammar
import Control.Lens.Comonocle (AComonocle, withComonocle)
import Control.Monad
import Control.Monad.ST (ST, runST)
import Control.Monad.Trans.Class (lift)
import Control.Monad.Trans.Reader (ReaderT, ask, local, runReaderT)
import Control.Monad.Trans.State.Strict
import Data.Aeson qualified as Aeson
import Data.Aeson.Decoding qualified as Decoding
import Data.Aeson.Decoding.ByteString.Lazy qualified as DecodingLazy
import Data.Aeson.Decoding.Tokens qualified as Tokens
import Data.Aeson.Encoding (Encoding)
import Data.Aeson.Encoding qualified as Encoding
import Data.Aeson.Encoding.Internal qualified as EncodingInternal
import Data.Aeson.Key (Key)
import Data.Aeson.Key qualified as Key
import Data.Aeson.KeyMap (KeyMap)
import Data.Aeson.KeyMap qualified as KeyMap
import Data.Aeson.Text (encodeToLazyText)
import Data.Aeson.Types
  (DotNetTime (..), JSONPathElement (..), Object, Value (..))
import Data.Aeson.Types qualified as Aeson (Parser, parserThrowError)
import Data.Bits (testBit, unsafeShiftL, (.|.))
import Data.Char (isAlpha, isAlphaNum, isDigit, isUpper)
import Data.ByteString.Builder qualified as Builder
import Data.ByteString.Lazy qualified as LByteString
import Data.Coerce
import Data.DList (DList)
import Data.DList qualified as DList
import Data.DList.DNonEmpty (DNonEmpty)
import Data.DList.DNonEmpty qualified as DNonEmpty
import Data.Fix (Fix (..), Mu, Nu, foldMu, foldNu, unfoldMu, unfoldNu)
import Data.Fixed (Fixed, HasResolution (..), Nano)
import Data.Foldable (toList)
import Data.Function (fix)
import Data.Functor.Compose (Compose (..))
import Data.Functor.Product qualified as Functor
import Data.Functor.Sum qualified as Functor
import Data.Functor.These (These1 (..))
import Data.HashMap.Strict (HashMap)
import Data.HashMap.Strict qualified as HashMap
import Data.HashSet (HashSet)
import Data.HashSet qualified as HashSet
import Data.Hashable (Hashable)
import Data.Int (Int8, Int16, Int32, Int64)
import Data.IntMap (IntMap)
import Data.IntMap qualified as IntMap
import Data.IntSet (IntSet)
import Data.IntSet qualified as IntSet
import Data.Kind
import Data.Type.Bool (type (&&))
import Data.Type.Coercion (coerceWith)
import Data.List
  (find, findIndices, intercalate, isPrefixOf, nub, sortOn, stripPrefix)
import Data.List.NonEmpty (NonEmpty, nonEmpty)
import Data.Map (Map)
import Data.Map qualified as Map
import Data.Map.Internal qualified as MapInternal
import Data.Maybe
import Data.Monoid (Ap (..))
import Data.Monoid qualified as Monoid
import Data.Ord (Down (..))
import Data.Primitive.Array (Array, arrayFromList, indexArray)
import Data.Primitive.PrimArray (PrimArray)
import Data.Primitive.SmallArray
  ( SmallArray, indexSmallArray, newSmallArray, unsafeFreezeSmallArray
  , writeSmallArray
  )
import Data.Primitive.Types (Prim)
import Data.Profunctor
import Data.Profunctor.Unsafe ((#.), (.#))
import Data.Proxy (Proxy (..))
import Data.Ratio (Ratio, denominator, numerator, (%))
import Data.Scientific
import Data.SOP (All, K (..), NP, hcollapse, hcpure)
import Data.Semigroup qualified as Semigroup
import Data.Sequence (Seq)
import Data.Sequence qualified as Seq
import Data.Set (Set)
import Data.Set qualified as Set
import Data.Strict qualified as Strict
import Data.String (IsString (..))
import Data.Tagged (Tagged (..))
import Data.Text (Text)
import Data.Text qualified as Text
import Data.Text.Encoding qualified as Text
import Data.Text.Read qualified as TextRead
import Data.Text.Unsafe qualified as Text (lengthWord8)
import Data.Text.Lazy qualified as LText
import Data.Text.Short (ShortText)
import Data.Text.Short qualified as ShortText
import Data.These (These (..))
import Data.Time
  ( CalendarDiffDays (..), CalendarDiffTime (..), Day, DayOfWeek (..)
  , DiffTime, LocalTime, NominalDiffTime, TimeOfDay, UTCTime, ZonedTime
  , defaultTimeLocale, formatTime, parseTimeM
  )
import Data.Time.Calendar.Month (Month)
import Data.Time.Calendar.Quarter (Quarter, QuarterOfYear (..))
import Data.Time.Clock.System (SystemTime (..))
import Data.Time.FromText qualified as TimeText
import Data.Traversable (for)
import Data.Tree (Forest, Tree (..))
import Data.Tuple (Solo (MkSolo), getSolo)
import Data.UUID.Types (UUID)
import Data.UUID.Types qualified as UUID
import Data.Vector (Vector)
import Data.Vector qualified as Vector
import Data.Vector.Mutable qualified as MVector
import Data.Vector.Generic qualified as VG
import Data.Vector.Primitive qualified as VP
import Data.Vector.Storable qualified as VS
import Data.Vector.Unboxed qualified as VU
import Data.Version (Version, parseVersion, showVersion)
import Data.Void (Void, absurd)
import Data.Word (Word8, Word16, Word32, Word64)
import Foreign.C.Types (CTime (..))
import Foreign.Storable (Storable)
import Control.Lens.Grammar.TypeScript
import GHC.Exts qualified as Exts
import GHC.Generics qualified as GHC
import Network.URI (URI)
import Network.URI qualified as URI
import Numeric.Natural (Natural)
import System.IO (Handle, hPutStr)
import Text.ParserCombinators.ReadP (readP_to_S)
import Type.Reflection
import Unsafe.Coerce (unsafeCoerce)
import Witherable qualified

-- $setup
-- >>> :set -XDeriveAnyClass -XDerivingStrategies -XDerivingVia
-- >>> :set -XOverloadedStrings -XRequiredTypeArguments -XTypeApplications
-- >>> import Control.Lens.Grammar
-- >>> import Data.Aeson qualified as Aeson
-- >>> import Data.Char (toLower)
-- >>> import Data.Text (Text)
-- >>> import GHC.Generics (Generic)
-- >>> import Data.Aeson.Encoding (encodingToLazyByteString)
-- >>> import Data.ByteString.Lazy.Char8 qualified as LByteString
-- >>> import Data.Aeson.Types (formatError)
-- >>> import System.IO (stdout)
-- >>> let explain err = formatError (jsonErrorPath err) (jsonErrorMessage err)

makePrisms ''Value
makePrisms ''These

-- Json grammars --

{- | A type with a JSON grammar, like @aeson@'s `Aeson.ToJSON`
& `Aeson.FromJSON` together, which every `JsonVal` interprets.
Its methods default to @aeson@'s defaults, & `json` to the
`GHC.Generic` grammar, by @aeson@'s default options.
-}
class Json a where

  -- | `Aeson.toJSON` & `Aeson.parseJSON`, as one grammar.
  json :: JsonVal p => p a a
  default json
    :: forall d f p
     . ( GHC.Generic a, GHC.Rep a ~ GHC.D1 d f, GSum f, Typeable a
       , EnumTag (AllNullary f) a, JsonVal p )
    => p a a
  json = jsonGeneric Aeson.defaultOptions
  {-# INLINABLE json #-}

  {- | `Data.Aeson.toJSONList` & `Data.Aeson.parseJSONList`,
  as one grammar, an array of values by default.
  `Char` and wrappers override it, so that a t'String' is a JSON string.
  -}
  jsonList :: JsonVal p => p [a] [a]
  jsonList = jsonArray json
  {-# INLINE jsonList #-}

  {- | `Data.Aeson.toJSONKey` & `Data.Aeson.parseJSONKey`
  as one grammar for the text keys of objects,
  or else `Nothing` for the keys of arrays of pairs.
  -}
  jsonKey :: Maybe (forall k. JsonStr k => k a a)
  jsonKey = Nothing

  {- | `Data.Aeson.toJSONKeyList` & `Data.Aeson.parseJSONKeyList`
  as one grammar for keys of lists, like `jsonList`.
  `Char` and wrappers override it.
  -}
  jsonKeyList :: Maybe (forall k. JsonStr k => k [a] [a])
  jsonKeyList = Nothing

  {- | `Data.Aeson.omitField` & `Data.Aeson.omittedField` together,
  as the value of a record's field which may be omitted, like `nearly`:
  it matches the value omitted by `Data.Aeson.omitNothingFields`,
  & reviews the value of a field omitted by `Data.Aeson.allowOmittedFields`.
  -}
  jsonOmitField :: Maybe (APrism' a ())
  jsonOmitField = Nothing

-- Running Json grammars --

-- | `Data.Aeson.parseJSON`
jsonParse :: Json a => Value -> Either JsonError a
jsonParse = runJsonParsor json
{-# INLINE jsonParse #-}

{- | `Data.Aeson.eitherDecode`, which reads the JSON text by @aeson@,
failing by its message for text which isn't JSON.
-}
jsonDecode :: Json a => LByteString.ByteString -> Either JsonError a
jsonDecode = runJsonDecodorTop json
{-# INLINE jsonDecode #-}

-- | `Data.Aeson.toJSON`
jsonPrint :: Json a => a -> Value
jsonPrint = either (\_ -> Null) id . jsonErrorPrint
{-# INLINE jsonPrint #-}

{- | `jsonPrint`, failing where the grammar doesn't print a value,
like a key which repeats.

>>> jsonErrorPrint (1 :: Int)
Right (Number 1.0)
-}
jsonErrorPrint :: Json a => a -> Either JsonError Value
jsonErrorPrint = runJsonPrintor json
{-# INLINE jsonErrorPrint #-}

-- | `Data.Aeson.toEncoding`
jsonEncode :: Json a => a -> Encoding
jsonEncode = either (\_ -> Encoding.null_) id . jsonErrorEncode
{-# INLINE jsonEncode #-}

-- | `jsonEncode`, failing where the grammar doesn't print a value.
jsonErrorEncode :: Json a => a -> Either JsonError Encoding
jsonErrorEncode = runJsonPrintor json
{-# INLINE jsonErrorEncode #-}

{- | @aeson@'s instances, derived from a `Json` instance, failing to parse
at the path of a t'JsonError', by its message: `Aeson.ToJSON` &
`Aeson.FromJSON`, with their fields omitted by `jsonOmitField`, &
`Aeson.ToJSONKey` & `Aeson.FromJSONKey`, by `jsonKey` & `jsonKeyList`,
or else as values, in arrays of pairs.

> data Point = Point {x :: Int, y :: Int}
>   deriving stock Generic
>   deriving anyclass Json
>   deriving (ToJSON, FromJSON) via ViaJson Point
-}
newtype ViaJson a = ViaJson a
  deriving stock (Eq, Ord, Show)

instance Json a => Aeson.ToJSON (ViaJson a) where
  toJSON (ViaJson a) = jsonPrint a
  toEncoding (ViaJson a) = jsonEncode a
  toJSONList vs = either (\_ -> Null) id
    (runJsonPrintor (jsonList @a) (coerce vs))
  toEncodingList vs = either (\_ -> Encoding.null_) id
    (runJsonPrintor (jsonList @a) (coerce vs))
  omitField (ViaJson a) = case jsonOmitField @a of
    Just omitted -> withPrism omitted $ \_ match ->
      either (const False) (const True) (match a)
    Nothing -> False
instance Json a => Aeson.FromJSON (ViaJson a) where
  parseJSON = either parseFailure (pure . ViaJson) . jsonParse
  parseJSONList =
    either parseFailure (pure . coerce) . runJsonParsor (jsonList @a)
  omittedField = case jsonOmitField @a of
    Just omitted -> withPrism omitted $ \omit _ -> Just (ViaJson (omit ()))
    Nothing -> Nothing
instance Json a => Aeson.ToJSONKey (ViaJson a) where
  toJSONKey = case jsonKey @a of
    Just key -> keyText (coerced >~ key)
    Nothing -> Aeson.ToJSONKeyValue Aeson.toJSON Aeson.toEncoding
  toJSONKeyList = case jsonKeyList @a of
    Just key -> keyText (coerced >~ key)
    Nothing -> Aeson.ToJSONKeyValue Aeson.toJSON Aeson.toEncoding
instance Json a => Aeson.FromJSONKey (ViaJson a) where
  fromJSONKey = case jsonKey @a of
    Just key -> keyParser (coerced >~ key)
    Nothing -> Aeson.FromJSONKeyValue Aeson.parseJSON
  fromJSONKeyList = case jsonKeyList @a of
    Just key -> keyParser (coerced >~ key)
    Nothing -> Aeson.FromJSONKeyValue Aeson.parseJSON

-- | Print a key's text, by a key grammar.
keyText
  :: (forall k. JsonStr k => k a a) -> Aeson.ToJSONKeyFunction a
keyText key =
  Aeson.ToJSONKeyText (runKeyPrintor key) (runKeyPrintor key)

-- | Parse a key's text, by a key grammar.
keyParser
  :: (forall k. JsonStr k => k a a) -> Aeson.FromJSONKeyFunction a
keyParser key = Aeson.FromJSONKeyTextParser
  (either parseFailure pure . runJsonParsor key . String)

-- | Fail to parse at the path of a t'JsonError', by its message.
parseFailure :: JsonError -> Aeson.Parser x
parseFailure err =
  Aeson.parserThrowError (jsonErrorPath err) (jsonErrorMessage err)

{- | `JsonVal` grammars describe JSON values: @null@, booleans, numbers,
strings, by `JsonStr`, arrays & objects, by `JsonTup` & `JsonObj`.
As `CocartesianChoice`s & `Filtrator`s, they have alternatives
(`>+<`, `>|<`) & partial isomorphisms (`>?`, `?<`).
Its numbers are bounded, & its integers integral, as @aeson@'s are.
-}
class
  ( CocartesianChoice p
  , Filtrator p
  , JsonStr p
  ) => JsonVal p where
  jsonNull :: p () ()
  jsonBool :: p Bool Bool
  jsonNumber :: p Scientific Scientific
  jsonInt :: p Int Int
  jsonInt = jsonBoundedInteger
  jsonInt8 :: p Int8 Int8
  jsonInt8 = jsonBoundedInteger
  jsonInt16 :: p Int16 Int16
  jsonInt16 = jsonBoundedInteger
  jsonInt32 :: p Int32 Int32
  jsonInt32 = jsonBoundedInteger
  jsonInt64 :: p Int64 Int64
  jsonInt64 = jsonBoundedInteger
  jsonWord :: p Word Word
  jsonWord = jsonBoundedInteger
  jsonWord8 :: p Word8 Word8
  jsonWord8 = jsonBoundedInteger
  jsonWord16 :: p Word16 Word16
  jsonWord16 = jsonBoundedInteger
  jsonWord32 :: p Word32 Word32
  jsonWord32 = jsonBoundedInteger
  jsonWord64 :: p Word64 Word64
  jsonWord64 = jsonBoundedInteger
  jsonInteger :: p Integer Integer
  jsonInteger = _Integer ?< jsonNumber
  jsonNatural :: p Natural Natural
  jsonNatural = _Natural ?< jsonNumber
  jsonDouble :: p Double Double
  jsonDouble = iso fromFloatDigits toRealFloat >~ jsonNumber
  {- | A homogeneous JSON array, like TypeScript's @T[]@, which is a tuple
  of a rest element, though interpreters may define it more efficiently.

  @jsonArray p = jsonTuple (manyP (jsonElem p))@
  -}
  jsonArray :: p a b -> p [a] [b]
  jsonArray p = jsonTuple (manyP (jsonElem p))
  {- | @null@ or a value, like @aeson@'s `Maybe`,
  though interpreters may define it more efficiently.

  @jsonNullable p = eotMaybe >~ jsonNull >+< p@
  -}
  jsonNullable :: p a b -> p (Maybe a) (Maybe b)
  jsonNullable p = eotMaybe >~ jsonNull >+< p
  {- | A pair, as an array of its two elements,
  though interpreters may define it more efficiently.

  @jsonPair p q = jsonTuple (jsonElem p >*< jsonElem q)@
  -}
  jsonPair :: p a b -> p c d -> p (a, c) (b, d)
  jsonPair p q = jsonTuple (jsonElem p >*< jsonElem q)
  {- | An object of a single property, as @aeson@ tags `Either`'s & sums'
  values, though interpreters may define it more efficiently.

  @jsonTag k p = jsonObjectStrict (k !: p)@
  -}
  jsonTag :: Text -> p a b -> p a b
  jsonTag k p = jsonObjectStrict (k !: p)
  {- | A `jsonDict` object of a `Map`, whose keys can't repeat,
  so that printing needn't check them.
  -}
  jsonMap
    :: Ord b
    => (forall k. JsonStr k => k a b)
    -> p c d -> p (Map a c) (Map b d)
  jsonMap key p = dimap Map.toList Map.fromList (jsonObject (jsonDict key p))
  {- | A `jsonDict` object of a `HashMap`, whose keys can't repeat,
  so that printing needn't check them.
  -}
  jsonHashMap
    :: (Eq b, Hashable b)
    => (forall k. JsonStr k => k a b)
    -> p c d -> p (HashMap a c) (HashMap b d)
  jsonHashMap key p =
    dimap HashMap.toList HashMap.fromList (jsonObject (jsonDict key p))
  jsonTuple :: (forall q. JsonTup p q => q a b) -> p a b
  jsonObject :: (forall q. JsonObj p q => q a b) -> p a b
  -- | A `jsonObject` which rejects the properties that it doesn't name.
  jsonObjectStrict :: (forall q. JsonObj p q => q a b) -> p a b
  jsonObjectStrict obj =
    jsonObject (obj *< dimap (const []) (const ()) (jsonDict jsonText zeroP))
  jsonValue :: p Value Value
  jsonValue = jsonTyped $ orP
    [ _Null >? jsonNull
    , _Bool >? jsonBool
    , _Number >? jsonNumber
    , _String >? jsonText
    , _Array . iso Vector.toList Vector.fromList >? jsonArray jsonValue
    , _Object . iso KeyMap.toList KeyMap.fromList
      >? jsonObject (jsonDict jsonKeyText jsonValue)
    ]

{- | A `rule` for a Haskell type, like a type definition,
named by its `Typeable` type, so that each type's rule is its own.

Rule names follow a convention: a module-qualified word, like @M.N.x@,
names a definition by its qualified name, and displays it unqualified,
as @x@, in error messages & TypeScript, whenever that's unambiguous.
So a type's rule is named by its fully qualified type, such as
@Data.Map.Internal.Map Data.Text.Internal.Text GHC.Types.Int@,
displayed as @Map Text Int@.
-}
jsonTyped
  :: forall a p. (Typeable a, JsonStr p) => p a a -> p a a
jsonTyped = rule (qualifiedName (SomeTypeRep (typeRep @a)))
{-# INLINE jsonTyped #-}

-- | A type, `show`n with its type constructors qualified by their modules.
qualifiedName :: SomeTypeRep -> String
qualifiedName (SomeTypeRep rep) = case (bracketed tyCon, args) of
  (Just "List", [arg]) -> "[" <> qualifiedName arg <> "]"
  (Just "Unit", []) -> "()"
  (Just _, _ : _ : _) ->
    "(" <> intercalate "," (map qualifiedName args) <> ")"
  _ -> unwords (qualified : map typeArgument args)
  where
    (tyCon, args) = splitApps rep
    qualified = tyConModule tyCon <> "." <> tyConName tyCon
    typeArgument arg@(SomeTypeRep argRep) = case splitApps argRep of
      (argCon, _ : _) | isNothing (bracketed argCon) ->
        "(" <> qualifiedName arg <> ")"
      _ -> qualifiedName arg
    -- The constructors of lists & tuples, which bracket their arguments.
    bracketed con = case (tyConModule con, tyConName con) of
      ("GHC.Types", "List") -> Just "List"
      ("GHC.Tuple", name) | name == "Unit" || "Tuple" `isPrefixOf` name ->
        Just name
      _ -> Nothing

{- | A rule name's display, with its module-qualified words unqualified,
by the naming convention of `jsonTyped`.
-}
unqualified :: String -> String
unqualified = \case
  [] -> []
  s@(c : rest)
    | isUpper c, (_ : _, '.' : after@(_ : _)) <- span identifier s ->
        unqualified after
    | identifier c -> let (word, others) = span identifier s in
        word <> unqualified others
    | otherwise -> c : unqualified rest
  where
    identifier c = isAlphaNum c || c == '_' || c == '\''

{- |
@fromString s = only s ?< jsonString@

@jsonString = iso Text.pack Text.unpack >~ jsonText@
-}
class
  ( Cochoice p
  , forall x y. (x ~ (), y ~ ()) => IsString (p x y)
  , forall x y. BackusNaurForm (p x y)
  ) => JsonStr p where
  jsonText :: p Text Text
  jsonString :: p String String
  jsonString = iso Text.pack Text.unpack >~ jsonText
  {- | A string matched from its `Text`, which is reviewed lazily
  as both its `Text` & an @aeson@ string `Encoding.Encoding'`,
  either of which an interpreter uses.
  -}
  jsonEncodedText
    :: APrism Text (Text, Encoding.Encoding' Text) a a -> p a a
  jsonEncodedText encoding = withPrism encoding $ \encode match ->
    prism' (fst . encode) (either (const Nothing) Just . match) ?< jsonText
  {- | An enumeration of strings, which a map's key may be,
  like TypeScript's union of string literals, @"a" | "b"@,
  by a table of strings & their values, & the index of each value in it,
  so that printing needn't search it.
  -}
  jsonEnumWith :: (a -> Int) -> [(Text, a)] -> p a a
  jsonEnumWith indexOf table =
    prism' (indexArray names . indexOf) (`lookup` table) ?< jsonText
    where
      names = arrayFromList (map fst table)

{- | An enumeration of strings, by `AComonocle`'s copies & their names,
which `jsonEnumWith` tables once, numbered as `fromEnumerable` numbers them.

>>> import Control.Lens (coerced)
>>> import Control.Lens.Comonocle (_BoundedEnum)
>>> import Data.Text qualified as Text
>>> newtype Order = Order Ordering deriving (Show)
>>> let name = Text.toLower . Text.pack . show @Ordering
>>> instance Json Order where json = coerced >~ jsonEnum _BoundedEnum name
>>> jsonPrint (Order GT)
String "gt"
>>> jsonParse @Order (Aeson.String "lt")
Right (Order LT)
-}
jsonEnum :: JsonStr p => AComonocle a a () () -> (a -> Text) -> p a a
jsonEnum mon name = withComonocle mon $ \split merge ->
  let copies = maybe [] enumerateFrom (preview fromEnumerable (0,()))
  in jsonEnumWith (fromIntegral . fst . review fromEnumerable . split)
    [(name a, a) | a <- map merge copies]
{-# INLINE jsonEnum #-}

{- | `JsonTup` grammars describe the elements of a JSON array.
As `Alternator`s they have optional elements (`optionalP`, `optionP`),
rest elements (`manyP`, `someP`) and alternatives (`>+<`, `>|<`),
like TypeScript's variadic tuple types, @[A, B?, ...C[]]@.
Its elements are `JsonVal` grammars, which determine its type.
-}
class Alternator q => JsonTup p q | q -> p where
  jsonElem :: p a b -> q a b

{- | `JsonObj` grammars describe the properties of a JSON object.
Each key may be read or written at most once.
A required property, @k !: v@, is like TypeScript's @{k: T}@,
and an optional property, @k ?: v@, may be missing, like @{k?: T}@.
A property with a default, @"limit" ?: jsonInt != 10@,
like @aeson@'s @.:?@ & @.!=@, is missing exactly when it's the default.
Its properties are `JsonVal` grammars, which determine its type.
-}
class (Monoidal q, CocartesianChoice q) => JsonObj p q | q -> p where
  (!:) :: Text -> p a b -> q a b
  (?:) :: Text -> p a b -> q (Maybe a) (Maybe b)
  {- | The properties of an object which aren't named by `!:` or `?:`,
  as a list of key-value pairs, by a grammar of keys & a grammar of values.

  On its own, it's a dictionary.

  > jsonObject (jsonDict jsonText json)
  > -- {"a": 1, "b": 2}  <->  [("a", 1), ("b", 2)]

  Beside named properties, it's the rest of them.

  > jsonObject ("id" !: json >*< jsonDict jsonText json)
  > -- {"id": 1, "a": true, "b": false}  <->  (1, [("a", True), ("b", False)])

  Parsing fails unless every remaining property matches both grammars,
  so a narrower key grammar than `jsonText`, like `jsonEnumWith`,
  restricts the keys allowed. Printing fails on a key which repeats,
  or which is also named. An object has at most one `jsonDict`.

  In TypeScript, it's an index signature, @{ [key: string]: T }@,
  or, of an enumeration of keys, a mapped type, @{ [key in K]?: T }@.
  -}
  jsonDict :: (forall k. JsonStr k => k a b) -> p c d -> q [(a, c)] [(b, d)]
infixr 7 !:, ?:

-- Errors --

{- | A located failure to decode, parse or print a `Value`.
Its path is relative to that `Value`, root first.
It expected one of the alternatives, none meaning just "unexpected".
Parsing found a `Value`, or decoding found text which isn't JSON,
by @aeson@'s message; printing doesn't show the Haskell value it found.
It failed within `rule`s, outermost first, branching where alternatives
failed alike; a `rule` it failed for as a whole is its expectation instead.
-}
data JsonError = JsonError
  { jsonErrorPath :: [JSONPathElement]
  , jsonErrorExpected :: [String]
  , jsonErrorFound :: Maybe (Either String Value)
  , jsonErrorSort :: JsonErrorSort
  , jsonErrorRules :: Forest String
  } deriving stock (Eq, Show)

-- | How a t'JsonError' failed, so that alternatives report the closest.
data JsonErrorSort
  = JsonIlliteral
  -- ^ a string literal mismatch; the alternative doesn't apply
  | JsonMismatch
  -- ^ the value was rejected as a whole
  | JsonMissing
  -- ^ the value was rejected for what it contains, lacks or repeats
  deriving stock (Eq, Ord, Show)

{- | The message of a t'JsonError', without its path, as @aeson@ words it.

>>> either jsonErrorMessage show (jsonParse @Bool (Aeson.String "yes"))
"expected boolean, but found \"yes\""
-}
jsonErrorMessage :: JsonError -> String
jsonErrorMessage err = case (jsonErrorFound err, jsonErrorExpected err) of
  (Just (Left syntax), _) -> syntax
  (Just (Right found), []) -> "unexpected " <> render found
  (Just (Right found), expected) ->
    "expected " <> alternatives expected <> ", but found " <> render found
  (Nothing, []) -> "cannot print"
  (Nothing, expected)
    | jsonErrorSort err == JsonMissing ->
        "cannot print " <> alternatives expected
    | otherwise -> "cannot print as " <> alternatives expected
  where
    render = abbreviate . LText.unpack . encodeToLazyText
    abbreviate str = if length str > 60 then take 57 str <> "..." else str
    alternatives = \case
      [] -> ""
      [e] -> e
      es -> intercalate ", " (init es) <> " or " <> last es

jsonUnexpected :: Maybe Value -> Either JsonError a
jsonUnexpected found =
  Left (JsonError [] [] (Right <$> found) JsonMismatch [])

jsonMismatch :: String -> Value -> Either JsonError a
jsonMismatch expected found =
  Left (JsonError [] [expected] (Just (Right found)) JsonMismatch [])

jsonMissing :: String -> Maybe Value -> Either JsonError a
jsonMissing expected found =
  Left (JsonError [] [expected] (Right <$> found) JsonMissing [])

countElements :: Int -> String
countElements n = show n <> if n == 1 then " element" else " elements"

jsonAt :: JSONPathElement -> Either JsonError a -> Either JsonError a
jsonAt el = onFailure (\err -> err {jsonErrorPath = el : jsonErrorPath err})
{-# INLINE jsonAt #-}

-- | Map a failure, sharing a success.
onFailure
  :: (JsonError -> JsonError) -> Either JsonError a -> Either JsonError a
onFailure f = \case
  Left err -> Left (f err)
  success -> success
{-# INLINE onFailure #-}


-- | Map a success strictly, sharing a failure.
onSuccess :: (a -> b) -> Either JsonError a -> Either JsonError b
onSuccess f = \case
  Left err -> Left err
  Right a -> Right $! f a
{-# INLINE onSuccess #-}

{- | A `rule` labels its failures as a whole,
like @(\<?\>)@ for parser combinators, and encloses its other failures.
-}
jsonRelabel :: String -> JsonError -> JsonError
jsonRelabel name err
  | null (jsonErrorPath err)
  , jsonErrorSort err /= JsonMissing = err {jsonErrorExpected = [name]}
  | otherwise = err {jsonErrorRules = [Node name (jsonErrorRules err)]}

{- | Combine the failures of alternatives: the deepest failure wins,
failures on the same value merge their expectations & rules,
and a string literal mismatch loses to any other failure.
-}
jsonOrElse :: JsonError -> JsonError -> JsonError
jsonOrElse err1 err2
  | depth1 /= depth2 = if depth1 > depth2 then err1 else err2
  | jsonErrorPath err1 == jsonErrorPath err2
  , jsonErrorFound err1 == jsonErrorFound err2 = err2
    { jsonErrorExpected =
        nub (jsonErrorExpected err1 <> jsonErrorExpected err2)
    , jsonErrorSort = max (jsonErrorSort err1) (jsonErrorSort err2)
    , jsonErrorRules = jsonErrorRules err1 <> jsonErrorRules err2
    }
  | jsonErrorSort err2 == JsonIlliteral
  , jsonErrorSort err1 /= JsonIlliteral = err1
  | otherwise = err2
  where
    depth1 = length (jsonErrorPath err1)
    depth2 = length (jsonErrorPath err2)

-- Parsing interpreters --

{- | t'JsonParsor' parses a `Value`. It may also have a t'Dispatch',
when it only accepts string literals, as values or as the values of
a key of objects, so that alternatives are chosen by lookup,
rather than tried in turn.
-}
data JsonParsor a b = JsonParsor
  { jsonParsorDispatch :: Maybe (Dispatch b)
  , runJsonParsor :: Value -> Either JsonError b
  {- | A string's text, when it parses every string by a function of its text
  which keeps its order, so that a map's keys parse by mapping them.
  -}
  , jsonParsorText :: Maybe (Text -> b)
  }

{- | Parsers by the string literal which they accept,
as the value itself, or as the value of a key.
-}
data Dispatch b = Dispatch
  { dispatchKey :: Maybe Key
  , dispatchTable :: Map Text (Value -> Either JsonError b)
  }

jsonParsor :: (Value -> Either JsonError b) -> JsonParsor a b
jsonParsor parse = JsonParsor Nothing parse Nothing
{-# INLINE jsonParsor #-}

-- | A primitive t'JsonParsor', matching its values.
primitiveParsor :: String -> (Value -> Maybe b) -> JsonParsor a b
primitiveParsor expected match = jsonParsor $ \v ->
  maybe (jsonMismatch expected v) Right (match v)
{-# INLINE primitiveParsor #-}

-- | A bounded integral t'JsonParsor'.
boundedIntParsor :: (Integral a, Bounded a) => JsonParsor a a
boundedIntParsor = jsonParsor $ \case
  v@(Number n) -> maybe (jsonUnexpected (Just v)) Right (toBoundedInteger n)
  v -> jsonMismatch "number" v
{-# INLINE boundedIntParsor #-}

-- | Transform a parser and its dispatch table alike.
mapParsing
  :: ((Value -> Either JsonError b) -> Value -> Either JsonError c)
  -> JsonParsor a b -> JsonParsor x c
mapParsing f parsor = JsonParsor
  { jsonParsorDispatch = retable <$> jsonParsorDispatch parsor
  , runJsonParsor = f (runJsonParsor parsor)
  , jsonParsorText = Nothing
  }
  where
    retable dispatch = dispatch {dispatchTable = f <$> dispatchTable dispatch}
{-# INLINE mapParsing #-}

dispatching :: Dispatch b -> Value -> Either JsonError b
dispatching (Dispatch Nothing table) = \case
  v@(String t) | Just p <- Map.lookup t table -> p v
  v -> Left (JsonError [] (literals table) (Just (Right v)) JsonIlliteral [])
dispatching (Dispatch (Just key) table) = \case
  v@(Object o) -> case KeyMap.lookup key o of
    Nothing -> jsonMissing ("key " <> showKey key) (Just v)
    Just (String t) | Just p <- Map.lookup t table -> p v
    Just tag ->
      Left $ JsonError [Key key] (literals table) (Just (Right tag))
        JsonIlliteral []
  v -> jsonMismatch "object" v

literals :: Map Text a -> [String]
literals = map show . Map.keys

orElse
  :: (Value -> Either JsonError b) -> (Value -> Either JsonError b)
  -> Value -> Either JsonError b
orElse p q v = case p v of
  Left err1 -> onFailure (jsonOrElse err1) (q v)
  success -> success

{- | t'TupParsor' parses the elements of a JSON array from a position,
in every way it can, so that optional and rest elements backtrack.
A tuple of fixed length also parses its elements from known positions.
-}
data TupParsor a b = TupParsor
  { tupParsorFixed :: Maybe (Int, Vector Value -> Int -> Either JsonError b)
  , runTupParsor :: Vector Value -> Int -> [Either JsonError (b, Int)]
  }

{- | t'ObjParsor' reads keys of an t'Object', ignoring other keys,
unless it reads the rest of them, those which the object doesn't name.
Its keys are known before parsing, so overlapping keys are found once,
as are its tags, keys which only accept string literals,
& whether its keys are all required, so that it has all of a shape's keys.
-}
data ObjParsor a b = ObjParsor
  { objParsorShapes :: [[Key]]
  , objParsorTags :: [(Key, Set Text)]
  , objParsorRequired :: Bool
  , runObjParsor
      :: forall r
       . HashSet Key -> Object -> (JsonError -> r) -> (b -> r) -> r
  }

instance Functor (JsonParsor a) where
  fmap f = mapParsing (fmap (onSuccess f))
  {-# INLINE fmap #-}
instance Witherable.Filterable (JsonParsor a) where
  mapMaybe = dimapMaybe Just
instance Filtrator JsonParsor
instance Profunctor JsonParsor where
  dimap _ g = fmap g . coerce
  lmap _ = coerce
  _ #. p = coerce p
  p .# _ = coerce p
  {-# INLINE dimap #-}
  {-# INLINE lmap #-}
  {-# INLINE (#.) #-}
  {-# INLINE (.#) #-}
instance Choice JsonParsor where
  left' = mapParsing (fmap (fmap Left))
  right' = mapParsing (fmap (fmap Right))
instance Cochoice JsonParsor where
  unleft = mapParsing (\parse v ->
    parse v >>= either pure (\_ -> jsonUnexpected (Just v)))
  unright = mapParsing (\parse v ->
    parse v >>= either (\_ -> jsonUnexpected (Just v)) pure)
instance CocartesianMonoidal JsonParsor where
  zeroP = falseP
  p >+< q = (Left <$> coerce p) >|< (Right <$> coerce q)
instance CocartesianChoice JsonParsor
instance DisjunctiveMonoid (JsonParsor a b) where
  falseP = jsonParsor (jsonUnexpected . Just)
  p >|< q = case (jsonParsorDispatch p, jsonParsorDispatch q) of
    (Just dispatch0, Just dispatch1)
      | dispatchKey dispatch0 == dispatchKey dispatch1 ->
          let
            dispatch = Dispatch (dispatchKey dispatch0) $ Map.unionWith orElse
              (dispatchTable dispatch0) (dispatchTable dispatch1)
          in
            JsonParsor (Just dispatch) (dispatching dispatch) Nothing
    _ -> JsonParsor Nothing (orElse (runJsonParsor p) (runJsonParsor q)) Nothing
instance BackusNaurForm (JsonParsor a b) where
  rule name p = (mapParsing (onFailure (jsonRelabel (unqualified name)) .) p)
    {jsonParsorText = jsonParsorText p}
  ruleRec name f = fix (rule name . f)
  {-# INLINE rule #-}
instance (x ~ (), y ~ ()) => IsString (JsonParsor x y) where
  fromString s = JsonParsor
    (Just (Dispatch Nothing (Map.singleton literal parse))) parse Nothing
    where
      literal = Text.pack s
      parse = \case
        String t | t == literal -> Right ()
        v -> Left (JsonError [] [show s] (Just (Right v)) JsonIlliteral [])
instance JsonStr JsonParsor where
  jsonText = (primitiveParsor "string" $ \case
    String t -> Just t
    _ -> Nothing) {jsonParsorText = Just id}
  {-# INLINE jsonText #-}
  -- | TsLiteral alternatives, dispatched by their string.
  jsonEnumWith indexOf table = orP
    [ dimap indexOf (const a) (only i >? fromString (Text.unpack literal))
    | (i, (literal, a)) <- zip [0 ..] table
    ]
instance JsonVal JsonParsor where
  jsonNull = jsonParsor $ \case
    Null -> Right ()
    v -> jsonMismatch "null" v
  {-# INLINE jsonNull #-}
  -- | As the default, but without trying @null@ before every value.
  jsonNullable p = jsonParsor $ \case
    Null -> Right Nothing
    v -> case runJsonParsor p v of
      Right b -> Right (Just b)
      Left err -> Left (jsonOrElse nullError err)
        where
          nullError = JsonError [] ["null"] (Just (Right v)) JsonMismatch []
  {-# INLINE jsonNullable #-}
  jsonBool = primitiveParsor "boolean" $ \case
    Bool b -> Just b
    _ -> Nothing
  {-# INLINE jsonBool #-}
  jsonNumber = primitiveParsor "number" $ \case
    Number n -> Just n
    _ -> Nothing
  {-# INLINE jsonNumber #-}
  jsonInt = boundedIntParsor
  {-# INLINE jsonInt #-}
  jsonInt8 = boundedIntParsor
  {-# INLINE jsonInt8 #-}
  jsonInt16 = boundedIntParsor
  {-# INLINE jsonInt16 #-}
  jsonInt32 = boundedIntParsor
  {-# INLINE jsonInt32 #-}
  jsonInt64 = boundedIntParsor
  {-# INLINE jsonInt64 #-}
  jsonWord = boundedIntParsor
  {-# INLINE jsonWord #-}
  jsonWord8 = boundedIntParsor
  {-# INLINE jsonWord8 #-}
  jsonWord16 = boundedIntParsor
  {-# INLINE jsonWord16 #-}
  jsonWord32 = boundedIntParsor
  {-# INLINE jsonWord32 #-}
  jsonWord64 = boundedIntParsor
  {-# INLINE jsonWord64 #-}
  jsonDouble = primitiveParsor "number" $ \case
    Number n -> Just (toRealFloat n)
    _ -> Nothing
  {-# INLINE jsonDouble #-}
  jsonValue = jsonParsor Right
  {-# INLINE jsonValue #-}
  -- | As the default, but mapping text keys, rather than parsing them.
  jsonMap key p = case jsonParsorText key of
    Just keyOf -> jsonParsor $ \case
      Object o -> Map.fromDistinctAscList <$> entries (KeyMap.toAscList o)
        where
          entries = \case
            [] -> Right []
            (k, v) : rest -> case runJsonParsor p v of
              Right b -> ((keyOf (Key.toText k), b) :) <$> entries rest
              Left err -> jsonAt (Key k) (Left err)
      v -> jsonMismatch "object" v
    Nothing -> dimap Map.toList Map.fromList (jsonObject (jsonDict key p))
  jsonArray p = jsonParsor $ \case
    Array arr -> go (Vector.length arr - 1) []
      where
        parse = runJsonParsor p
        go i acc
          | i < 0 = Right acc
          | otherwise = case parse (Vector.unsafeIndex arr i) of
              Right b -> go (i - 1) (b : acc)
              Left err -> firstError 0 i err
        firstError j limit fallback
          | j >= limit = jsonAt (Index limit) (Left fallback)
          | otherwise = case parse (Vector.unsafeIndex arr j) of
              Left err -> jsonAt (Index j) (Left err)
              Right _ -> firstError (j + 1) limit fallback
    v -> jsonMismatch "array" v
  {-# INLINE jsonArray #-}
  jsonTuple tup = tupleParsor (tup @TupParsor)
  jsonObject obj = objectParsor False obj
  jsonObjectStrict obj = objectParsor True obj
  {-# INLINE jsonObject #-}
  {-# INLINE jsonObjectStrict #-}

tupleParsor :: TupParsor a b -> JsonParsor a b
tupleParsor parsor = jsonParsor $ \case
  Array arr | Just (n, fixed) <- tupParsorFixed parsor ->
    fixed arr 0 >>= \b ->
      if n == Vector.length arr then Right b
      else jsonMissing (countElements n) (Just (Array arr))
  Array arr ->
    let
      outcomes = runTupParsor parsor arr 0
      incomplete = \case
        Left err -> err
        Right (_, n) ->
          JsonError [] [countElements n] (Just (Right (Array arr)))
            JsonMissing []
    in
      case [b | Right (b, n) <- outcomes, n == Vector.length arr] of
        b : _ -> Right b
        [] -> Left (foldl jsonOrElse unexpected (map incomplete outcomes))
          where
            unexpected =
              JsonError [] [] (Just (Right (Array arr))) JsonMismatch []
  v -> jsonMismatch "array" v
{-# INLINE tupleParsor #-}

{- | Parse an t'Object' by its properties, and, if it's rejecting,
reject the first property which isn't named, as `jsonObjectStrict`'s
default would, but without parsing the rest of the properties.
-}
objectParsor :: Bool -> ObjParsor a b -> JsonParsor a b
objectParsor rejecting obj = JsonParsor dispatch parse Nothing
  where
    overlap = foldr ((<|>) . duplicateKey) Nothing (objParsorShapes obj)
    parse = \case
      Object o -> case overlap of
        Just key ->
          jsonMissing ("another key " <> showKey key) (Just (Object o))
        Nothing -> runObjParsor obj named o Left $ \b ->
          if rejecting && exactSize /= Just (KeyMap.size o)
            then case find (not . (`HashSet.member` named) . fst)
              (KeyMap.toList o) of
                Just (k, v) -> jsonAt (Key k) (jsonUnexpected (Just v))
                Nothing -> Right b
            else Right b
      v -> jsonMismatch "object" v
    named = HashSet.fromList (concat (objParsorShapes obj))
    -- The size of an object having only the keys of its parsed shape,
    -- when its keys are all required & its shapes are the same size.
    exactSize = case nub (map length (objParsorShapes obj)) of
      [size] | objParsorRequired obj -> Just size
      _ -> Nothing
    dispatch = case objParsorTags obj of
      (key, tags) : _ ->
        Just (Dispatch (Just key) (Map.fromSet (const parse) tags))
      [] -> Nothing
{-# INLINE objectParsor #-}

instance Functor (TupParsor a) where
  fmap f (TupParsor fixed general) = TupParsor
    (fmap (\p arr i -> onSuccess f (p arr i)) <$> fixed)
    (\arr i -> map (fmap (first' f)) (general arr i))
instance Applicative (TupParsor a) where
  pure b = TupParsor (Just (0, \_ _ -> Right b)) (\_ i -> [Right (b, i)])
  TupParsor fixed0 general0 <*> TupParsor fixed1 general1 =
    TupParsor (liftA2 sequenced fixed0 fixed1) backtracking
    where
      sequenced (n0, p) (n1, q) = (n0 + n1, \arr i -> case p arr i of
        Left err -> Left err
        Right f -> onSuccess f (q arr $! i + n0))
      backtracking arr i = general0 arr i >>= \case
        Left err -> [Left err]
        Right (f, j) -> map (fmap (first' f)) (general1 arr j)
instance Profunctor TupParsor where
  dimap _ g = coerce . fmap g
  _ #. p = coerce p
  p .# _ = coerce p
instance Choice TupParsor where
  left' = alternate . Left
  right' = alternate . Right
instance CocartesianMonoidal TupParsor
instance CocartesianChoice TupParsor where
  alternate = either (fmap Left . coerce) (fmap Right . coerce)
instance DisjunctiveMonoid (TupParsor a b) where
  falseP = TupParsor Nothing (\_ _ -> [])
  p >|< q = TupParsor Nothing $ \arr i ->
    runTupParsor p arr i <> runTupParsor q arr i
-- | `manyP` tries longer repetitions first, never repeating an empty match.
instance Distributor TupParsor where
  manyP (TupParsor _ p) = TupParsor Nothing go
    where
      go arr i = concatMap step (p arr i) <> [Right ([], i)]
        where
          step = \case
            Left err -> [Left err]
            Right (b, j) | j > i -> map (fmap (first' (b :))) (go arr j)
            Right _ -> []
instance Alternative (TupParsor a) where
  empty = falseP
  (<|>) = (>|<)
  many = lmap repeat . manyP
  some = lmap repeat . someP
instance Alternator TupParsor
instance JsonTup JsonParsor TupParsor where
  jsonElem p = TupParsor
    (Just (1, jsonElement))
    (\arr i -> [(, i + 1) <$> jsonElement arr i])
    where
      jsonElement arr i = case arr Vector.!? i of
        Nothing ->
          jsonMissing ("at least " <> countElements (i + 1)) (Just (Array arr))
        Just v -> jsonAt (Index i) (runJsonParsor p v)

instance Functor (ObjParsor a) where
  fmap f (ObjParsor keys tags required p) = ObjParsor keys tags required
    (\named o err ok -> p named o err (\b -> ok $! f b))
  {-# INLINE fmap #-}
instance Applicative (ObjParsor a) where
  pure b = ObjParsor [[]] [] True (\_ _ _ ok -> ok b)
  ObjParsor keys0 tags0 required0 p0 <*> ObjParsor keys1 tags1 required1 p1 =
    ObjParsor (liftA2 (<>) keys0 keys1) (tags0 <> tags1)
      (required0 && required1) $ \named o err ok ->
      p0 named o err (\f -> p1 named o err (\x -> ok $! f x))
  liftA2 f
    (ObjParsor keys0 tags0 required0 p0)
    (ObjParsor keys1 tags1 required1 p1) =
    ObjParsor (liftA2 (<>) keys0 keys1) (tags0 <> tags1)
      (required0 && required1) $ \named o err ok ->
      p0 named o err (\x -> p1 named o err (\y -> ok $! f x y))
  ObjParsor keys0 tags0 required0 p0 *> ObjParsor keys1 tags1 required1 p1 =
    ObjParsor (liftA2 (<>) keys0 keys1) (tags0 <> tags1)
      (required0 && required1) $ \named o err ok ->
      p0 named o err (\_ -> p1 named o err ok)
  ObjParsor keys0 tags0 required0 p0 <* ObjParsor keys1 tags1 required1 p1 =
    ObjParsor (liftA2 (<>) keys0 keys1) (tags0 <> tags1)
      (required0 && required1) $ \named o err ok ->
      p0 named o err (\x -> p1 named o err (\_ -> ok x))
  {-# INLINE pure #-}
  {-# INLINE (<*>) #-}
  {-# INLINE liftA2 #-}
  {-# INLINE (*>) #-}
  {-# INLINE (<*) #-}
instance Profunctor ObjParsor where
  dimap _ g (ObjParsor keys tags required p) = ObjParsor keys tags required
    (\named o err ok -> p named o err (\b -> ok $! g b))
  lmap _ = coerce
  _ #. p = coerce p
  p .# _ = coerce p
  {-# INLINE dimap #-}
  {-# INLINE lmap #-}
  {-# INLINE (#.) #-}
  {-# INLINE (.#) #-}
instance Choice ObjParsor where
  left' = fmap Left . coerce
  right' = fmap Right . coerce
  {-# INLINE left' #-}
  {-# INLINE right' #-}
instance CocartesianMonoidal ObjParsor
instance CocartesianChoice ObjParsor where
  alternate = either (fmap Left . coerce) (fmap Right . coerce)
  {-# INLINE alternate #-}
instance DisjunctiveMonoid (ObjParsor a b) where
  falseP = ObjParsor [] [] True
    (\_ o err _ -> err (JsonError [] [] (Just (Right (Object o)))
      JsonMismatch []))
  p >|< q = ObjParsor (objParsorShapes p <> objParsorShapes q) []
    (objParsorRequired p && objParsorRequired q) $
    \named o err ok -> runObjParsor p named o
      (\e1 -> runObjParsor q named o (\e2 -> err (jsonOrElse e1 e2)) ok)
      ok
instance JsonObj JsonParsor ObjParsor where
  jsonDict key p = ObjParsor [[]] [] False $ \named o err ok ->
    case for [kv | kv@(k, _) <- KeyMap.toList o, not (HashSet.member k named)]
      (\(k, v) -> jsonAt (Key k) $
        (,) <$> runJsonParsor key (String (Key.toText k))
            <*> runJsonParsor p v) of
      Left e -> err e
      Right kvs -> ok kvs
  k !: p = ObjParsor [[key]] tags True $ \_ o err ok ->
    case KeyMap.lookup key o of
      Nothing -> err (JsonError [] ["key " <> show k]
        (Just (Right (Object o))) JsonMissing [])
      Just v -> case runJsonParsor p v of
        Left e -> err (e {jsonErrorPath = Key key : jsonErrorPath e})
        Right b -> ok b
    where
      key = Key.fromText k
      tags = case jsonParsorDispatch p of
        Just (Dispatch Nothing table) -> [(key, Map.keysSet table)]
        _ -> []
  k ?: p = ObjParsor [[key]] [] False $ \_ o err ok ->
    case KeyMap.lookup key o of
      Nothing -> ok Nothing
      Just v -> case runJsonParsor p v of
        Left e -> err (e {jsonErrorPath = Key key : jsonErrorPath e})
        Right b -> ok (Just b)
    where
      key = Key.fromText k
  {-# INLINE (!:) #-}
  {-# INLINE (?:) #-}

duplicateKey :: [Key] -> Maybe Key
duplicateKey keys
  | ascending id || ascending shortlex = Nothing
  | HashSet.size (HashSet.fromList keys) == length keys = Nothing
  | otherwise = go HashSet.empty keys
  where
    ascending :: Ord b => (Key -> b) -> Bool
    ascending f = and (zipWith (\k j -> f k < f j) keys (drop 1 keys))
    shortlex key = (Text.lengthWord8 (Key.toText key), key)
    go _ [] = Nothing
    go seen (key : rest)
      | HashSet.member key seen = Just key
      | otherwise = go (HashSet.insert key seen) rest

showKey :: Key -> String
showKey = show . Key.toText

-- Decoding interpreters --

-- | A CPS decoder over @aeson@'s streaming `Tokens.Tokens`.
type Decode b =
  forall k r
   . Tokens.Tokens k String -> (b -> k -> r) -> (JsonError -> r) -> r

-- | t'JsonDecodor' decodes a `Tokens.Tokens` stream directly without `Value`.
data JsonDecodor a b = JsonDecodor
  { runJsonDecodor :: Decode b
  , decodorText :: Maybe (Text -> b)
  }

decodor :: Decode b -> JsonDecodor a b
decodor d = JsonDecodor d Nothing
{-# INLINE decodor #-}

runJsonDecodorTop
  :: JsonDecodor a b -> LByteString.ByteString -> Either JsonError b
runJsonDecodorTop dec bytes =
  runJsonDecodor dec (DecodingLazy.lbsToTokens bytes)
    (\b trailing ->
      if LByteString.all isJsonSpace trailing
        then Right b
        else Left (syntaxError "Trailing garbage"))
    Left
  where
    isJsonSpace w = w == 0x20 || w == 0x0a || w == 0x0d || w == 0x09
{-# INLINE runJsonDecodorTop #-}

syntaxError :: String -> JsonError
syntaxError syntax = JsonError [] [] (Just (Left syntax)) JsonMismatch []

isSyntaxError :: JsonError -> Bool
isSyntaxError err = case jsonErrorFound err of
  Just (Left _) -> True
  _ -> False

errUnexpected :: Value -> JsonError
errUnexpected v = JsonError [] [] (Just (Right v)) JsonMismatch []

errMismatch :: String -> Value -> JsonError
errMismatch expected v =
  JsonError [] [expected] (Just (Right v)) JsonMismatch []

errMissing :: String -> Value -> JsonError
errMissing expected v =
  JsonError [] [expected] (Just (Right v)) JsonMissing []

prefixAt :: JSONPathElement -> JsonError -> JsonError
prefixAt el err
  | isSyntaxError err = err
  | otherwise = err {jsonErrorPath = el : jsonErrorPath err}

failToken
  :: Tokens.Tokens k String -> (Value -> JsonError) -> (JsonError -> r) -> r
failToken tk mkErr err = case Decoding.toEitherValue tk of
  Left syntax -> err (syntaxError syntax)
  Right (v, _) -> err (mkErr v)

attachFound :: Tokens.Tokens k String -> JsonError -> JsonError
attachFound tk err = case jsonErrorFound err of
  Nothing -> case Decoding.toEitherValue tk of
    Left syntax -> syntaxError syntax
    Right (v, _) -> err {jsonErrorFound = Just (Right v)}
  Just _ -> err

valueToTokens :: Value -> k -> Tokens.Tokens k String
valueToTokens val k = case val of
  Null -> Tokens.TkLit Tokens.LitNull k
  Bool True -> Tokens.TkLit Tokens.LitTrue k
  Bool False -> Tokens.TkLit Tokens.LitFalse k
  Number s -> Tokens.TkNumber (Tokens.NumScientific s) k
  String t -> Tokens.TkText t k
  Array arr -> Tokens.TkArrayOpen (goArr 0)
    where
      n = Vector.length arr
      goArr i
        | i >= n = Tokens.TkArrayEnd k
        | otherwise = Tokens.TkItem
            (valueToTokens (Vector.unsafeIndex arr i) (goArr (i + 1)))
  Object o -> Tokens.TkRecordOpen (goObj (KeyMap.toList o))
    where
      goObj = \case
        [] -> Tokens.TkRecordEnd k
        (key, v) : rest -> Tokens.TkPair key (valueToTokens v (goObj rest))

parseViaDecodor :: JsonDecodor a b -> JsonParsor a b
parseViaDecodor p = jsonParsor $ \v ->
  runJsonDecodor p (valueToTokens v ()) (\b _ -> Right b) Left

fallbackDecodor :: JsonParsor a b -> Decode b
fallbackDecodor p tk ok err = case Decoding.toEitherValue tk of
  Left syntax -> err (syntaxError syntax)
  Right (v, k) -> case runJsonParsor p v of
    Left e -> err e
    Right b -> ok b k

skipTokens :: Tokens.Tokens k String -> Either String k
skipTokens = \case
  Tokens.TkLit _ k -> Right k
  Tokens.TkText _ k -> Right k
  Tokens.TkNumber _ k -> Right k
  Tokens.TkArrayOpen arr -> skipArray arr
  Tokens.TkRecordOpen record -> skipRecord record
  Tokens.TkErr e -> Left e
  where
    skipArray = \case
      Tokens.TkItem v -> skipTokens v >>= skipArray
      Tokens.TkArrayEnd k -> Right k
      Tokens.TkArrayErr e -> Left e
    skipRecord = \case
      Tokens.TkPair _ v -> skipTokens v >>= skipRecord
      Tokens.TkRecordEnd k -> Right k
      Tokens.TkRecordErr e -> Left e

tokenScientific :: Tokens.Number -> Scientific
tokenScientific = \case
  Tokens.NumInteger i -> fromInteger i
  Tokens.NumDecimal s -> s
  Tokens.NumScientific s -> s
{-# INLINE tokenScientific #-}

tokenDouble :: Tokens.Number -> Double
tokenDouble = \case
  Tokens.NumInteger i -> fromInteger i
  Tokens.NumDecimal s -> toRealFloat s
  Tokens.NumScientific s -> toRealFloat s
{-# INLINE tokenDouble #-}

decodeNumber :: (Tokens.Number -> Maybe b) -> Decode b
decodeNumber match tk ok err = case tk of
  Tokens.TkNumber num k -> case match num of
    Just b -> b `seq` ok b k
    Nothing -> failToken tk errUnexpected err
  Tokens.TkErr e -> err (syntaxError e)
  _ -> failToken tk (errMismatch "number") err
{-# INLINE decodeNumber #-}

decodeBoundedInt :: forall a. (Integral a, Bounded a) => Decode a
decodeBoundedInt = decodeNumber $ \case
  Tokens.NumInteger i | i >= lo && i <= hi -> Just (fromInteger i)
  Tokens.NumDecimal s -> toBoundedInteger s
  Tokens.NumScientific s -> toBoundedInteger s
  _ -> Nothing
  where
    lo = toInteger (minBound @a)
    hi = toInteger (maxBound @a)
{-# INLINE decodeBoundedInt #-}

newtype Dec b = Dec (Decode b)

data FixedTup b = FixedTup !Int
  (forall k r
   . Int -> Tokens.TkArray k String
  -> (b -> Tokens.TkArray k String -> r)
  -> (JsonError -> r) -> r)

-- | Fixed-arity tuple decoder, or fallback to t'TupParsor' for variadic ones.
data TupDecodor a b = TupDecodor
  { tupDecodorFixed :: Maybe (FixedTup b)
  , tupDecodorParsor :: TupParsor a b
  }

data FieldSlot = FieldSlot !Int (Dec Exts.Any)

data ObjShape b = ObjShape
  !Int
  (DList (Key, Dec Exts.Any))
  (forall r
   . Int -> Word64 -> SmallArray Exts.Any
  -> (JsonError -> r) -> (b -> r) -> r)

-- | Single-shape streaming object decoder, or fallback to t'ObjParsor'.
data ObjDecodor a b = ObjDecodor
  { objDecodorShape :: Maybe (ObjShape b)
  , objDecodorParsor :: ObjParsor a b
  }

unsetSlot :: Exts.Any
unsetSlot = unsafeCoerce ()

instance Functor (JsonDecodor a) where
  fmap f p = JsonDecodor
    (\tk ok err -> runJsonDecodor p tk
      (\b k -> let y = f b in y `seq` ok y k) err)
    ((f .) <$> decodorText p)
  {-# INLINE fmap #-}
instance Witherable.Filterable (JsonDecodor a) where
  mapMaybe = dimapMaybe Just
instance Filtrator JsonDecodor
instance Profunctor JsonDecodor where
  dimap _ g = fmap g . coerce
  lmap _ = coerce
  _ #. p = coerce p
  p .# _ = coerce p
  {-# INLINE dimap #-}
  {-# INLINE lmap #-}
  {-# INLINE (#.) #-}
  {-# INLINE (.#) #-}
instance Choice JsonDecodor where
  left' = fmap Left . coerce
  right' = fmap Right . coerce
instance Cochoice JsonDecodor where
  unleft p = decodor $ \tk ok err -> runJsonDecodor p tk
    (\e k -> either (\b -> ok b k) (\_ -> failToken tk errUnexpected err) e)
    err
  unright p = decodor $ \tk ok err -> runJsonDecodor p tk
    (\e k -> either (\_ -> failToken tk errUnexpected err) (\b -> ok b k) e)
    err
instance CocartesianMonoidal JsonDecodor where
  zeroP = falseP
  p >+< q = decodor $ \tk ok err -> runJsonDecodor p tk
    (\b k -> ok (Left b) k)
    (\e1 -> if isSyntaxError e1
      then err e1
      else runJsonDecodor q tk
        (\d k -> ok (Right d) k)
        (\e2 -> err (if isSyntaxError e2 then e2 else jsonOrElse e1 e2)))
  {-# INLINE (>+<) #-}
instance CocartesianChoice JsonDecodor
instance DisjunctiveMonoid (JsonDecodor a b) where
  falseP = decodor $ \tk _ err -> failToken tk errUnexpected err
  p >|< q = decodor $ \tk ok err -> runJsonDecodor p tk ok $ \e1 ->
    if isSyntaxError e1
      then err e1
      else runJsonDecodor q tk ok $ \e2 ->
        err (if isSyntaxError e2 then e2 else jsonOrElse e1 e2)
  {-# INLINE (>|<) #-}
instance BackusNaurForm (JsonDecodor a b) where
  rule name p = JsonDecodor
    (\tk ok err -> runJsonDecodor p tk ok $ \e ->
      err (if isSyntaxError e then e else jsonRelabel (unqualified name) e))
    (decodorText p)
  ruleRec name f = fix (rule name . f)
  {-# INLINE rule #-}
instance (x ~ (), y ~ ()) => IsString (JsonDecodor x y) where
  fromString s = decodor $ \tk ok err -> case tk of
    Tokens.TkText t k | t == literal -> ok () k
    Tokens.TkText t _ -> err
      (JsonError [] [show s] (Just (Right (String t))) JsonIlliteral [])
    Tokens.TkErr e -> err (syntaxError e)
    _ -> failToken tk
      (\v -> JsonError [] [show s] (Just (Right v)) JsonIlliteral []) err
    where
      literal = Text.pack s
  {-# INLINE fromString #-}
instance JsonStr JsonDecodor where
  jsonText = JsonDecodor
    (\tk ok err -> case tk of
      Tokens.TkText t k -> ok t k
      Tokens.TkErr e -> err (syntaxError e)
      _ -> failToken tk (errMismatch "string") err)
    (Just id)
  {-# INLINE jsonText #-}
  jsonEnumWith _ table = decodor $ \tk ok err -> case tk of
    Tokens.TkText t k -> case HashMap.lookup t tableMap of
      Just a -> ok a k
      Nothing -> err
        (JsonError [] expected (Just (Right (String t))) JsonMismatch [])
    Tokens.TkErr e -> err (syntaxError e)
    _ -> failToken tk
      (\v -> JsonError [] expected (Just (Right v)) JsonMismatch []) err
    where
      tableMap = HashMap.fromList table
      expected = [show (Text.unpack literal) | (literal, _) <- table]
  {-# INLINE jsonEnumWith #-}
instance JsonVal JsonDecodor where
  jsonNull = decodor $ \tk ok err -> case tk of
    Tokens.TkLit Tokens.LitNull k -> ok () k
    Tokens.TkErr e -> err (syntaxError e)
    _ -> failToken tk (errMismatch "null") err
  jsonNullable p = decodor $ \tk ok err -> case tk of
    Tokens.TkLit Tokens.LitNull k -> ok Nothing k
    Tokens.TkErr e -> err (syntaxError e)
    _ -> runJsonDecodor p tk
      (\b k -> ok (Just b) k)
      (\e -> if isSyntaxError e
        then err e
        else failToken tk (\v -> jsonOrElse (errMismatch "null" v) e) err)
  jsonBool = decodor $ \tk ok err -> case tk of
    Tokens.TkLit Tokens.LitTrue k -> ok True k
    Tokens.TkLit Tokens.LitFalse k -> ok False k
    Tokens.TkErr e -> err (syntaxError e)
    _ -> failToken tk (errMismatch "boolean") err
  jsonNumber = decodor (decodeNumber (Just . tokenScientific))
  jsonInt = decodor decodeBoundedInt
  jsonInt8 = decodor decodeBoundedInt
  jsonInt16 = decodor decodeBoundedInt
  jsonInt32 = decodor decodeBoundedInt
  jsonInt64 = decodor decodeBoundedInt
  jsonWord = decodor decodeBoundedInt
  jsonWord8 = decodor decodeBoundedInt
  jsonWord16 = decodor decodeBoundedInt
  jsonWord32 = decodor decodeBoundedInt
  jsonWord64 = decodor decodeBoundedInt
  jsonInteger = decodor $ decodeNumber $ \case
    Tokens.NumInteger i -> Just i
    Tokens.NumDecimal s -> preview _Integer s
    Tokens.NumScientific s -> preview _Integer s
  jsonNatural = decodor $ decodeNumber $ \case
    Tokens.NumInteger i | i >= 0 -> Just (fromInteger i)
    Tokens.NumDecimal s -> preview _Natural s
    Tokens.NumScientific s -> preview _Natural s
    _ -> Nothing
  jsonDouble = decodor (decodeNumber (Just . tokenDouble))
  jsonValue = decodor $ \tk ok err -> case Decoding.toEitherValue tk of
    Left syntax -> err (syntaxError syntax)
    Right (v, k) -> ok v k
  jsonArray p = decodor $ \tk ok err -> case tk of
    Tokens.TkArrayOpen arr0 -> go 0 [] arr0
      where
        go i acc = \case
          Tokens.TkArrayEnd k -> ok (reverse acc) k
          Tokens.TkArrayErr e -> err (syntaxError e)
          Tokens.TkItem v -> runJsonDecodor p v
            (\b rest -> let i' = i + 1 in i' `seq` go i' (b : acc) rest)
            (\e -> err (prefixAt (Index i) e))
    Tokens.TkErr e -> err (syntaxError e)
    _ -> failToken tk (errMismatch "array") err
  jsonTag k p = decodor $ \tk ok err -> case tk of
    Tokens.TkRecordOpen (Tokens.TkPair k' v) | k' == key ->
      runJsonDecodor p v
        (\b -> \case
          Tokens.TkRecordEnd rest -> ok b rest
          Tokens.TkRecordErr e -> err (syntaxError e)
          Tokens.TkPair extra ev ->
            failToken ev (prefixAt (Key extra) . errUnexpected) err)
        (\e -> err (prefixAt (Key k') e))
    Tokens.TkRecordOpen _ ->
      fallbackDecodor (objectParsor True (k !: parseViaDecodor p)) tk ok err
    Tokens.TkErr e -> err (syntaxError e)
    _ -> failToken tk (errMismatch "object") err
    where
      key = Key.fromText k
  jsonMap = decodeMapWith Map.empty Map.insert
  jsonHashMap = decodeMapWith HashMap.empty HashMap.insert
  jsonTuple tup = case tupDecodorFixed dec of
    Just (FixedTup n run) -> decodor $ \tk ok err -> case tk of
      Tokens.TkArrayOpen arr -> run 0 arr
        (\b rest -> case rest of
          Tokens.TkArrayEnd k -> ok b k
          Tokens.TkArrayErr e -> err (syntaxError e)
          Tokens.TkItem _ ->
            failToken tk (errMissing (countElements n)) err)
        (\e -> err (attachFound tk e))
      Tokens.TkErr e -> err (syntaxError e)
      _ -> failToken tk (errMismatch "array") err
    Nothing -> decodor (fallbackDecodor (tupleParsor (tupDecodorParsor dec)))
    where
      dec = tup @TupDecodor
  jsonObject obj = objectDecodor False (obj @ObjDecodor)
  jsonObjectStrict obj = objectDecodor True (obj @ObjDecodor)
  {-# INLINE jsonNull #-}
  {-# INLINE jsonNullable #-}
  {-# INLINE jsonBool #-}
  {-# INLINE jsonNumber #-}
  {-# INLINE jsonInt #-}
  {-# INLINE jsonInt8 #-}
  {-# INLINE jsonInt16 #-}
  {-# INLINE jsonInt32 #-}
  {-# INLINE jsonInt64 #-}
  {-# INLINE jsonWord #-}
  {-# INLINE jsonWord8 #-}
  {-# INLINE jsonWord16 #-}
  {-# INLINE jsonWord32 #-}
  {-# INLINE jsonWord64 #-}
  {-# INLINE jsonInteger #-}
  {-# INLINE jsonNatural #-}
  {-# INLINE jsonDouble #-}
  {-# INLINE jsonValue #-}
  {-# INLINE jsonArray #-}
  {-# INLINE jsonTag #-}
  {-# INLINE jsonMap #-}
  {-# INLINE jsonHashMap #-}
  {-# INLINE jsonTuple #-}
  {-# INLINE jsonObject #-}
  {-# INLINE jsonObjectStrict #-}

decodeMapWith
  :: m
  -> (b -> d -> m -> m)
  -> (forall k. JsonStr k => k a b)
  -> JsonDecodor c d
  -> JsonDecodor m0 m
decodeMapWith emptyMap insertEntry key p = decodor $ \tk ok err -> case tk of
  Tokens.TkRecordOpen rec0 -> case decodorText keyDec of
    Just keyOf -> goText emptyMap rec0
      where
        goText acc = \case
          Tokens.TkRecordEnd k -> ok acc k
          Tokens.TkRecordErr e -> err (syntaxError e)
          Tokens.TkPair k v -> runJsonDecodor p v
            (\b rest ->
              let acc' = insertEntry (keyOf (Key.toText k)) b acc
              in acc' `seq` goText acc' rest)
            (\e -> err (prefixAt (Key k) e))
    Nothing -> goKey emptyMap rec0
      where
        goKey acc = \case
          Tokens.TkRecordEnd k -> ok acc k
          Tokens.TkRecordErr e -> err (syntaxError e)
          Tokens.TkPair k v ->
            runJsonDecodor keyDec (Tokens.TkText (Key.toText k) ())
              (\kVal _ -> runJsonDecodor p v
                (\b rest ->
                  let acc' = insertEntry kVal b acc
                  in acc' `seq` goKey acc' rest)
                (\e -> err (prefixAt (Key k) e)))
              (\e -> err (prefixAt (Key k) e))
  Tokens.TkErr e -> err (syntaxError e)
  _ -> failToken tk (errMismatch "object") err
  where
    keyDec = key @JsonDecodor
{-# INLINE decodeMapWith #-}

objectDecodor :: forall a b. Bool -> ObjDecodor a b -> JsonDecodor a b
objectDecodor rejecting obj = case objDecodorShape obj of
  Just (ObjShape n fieldsD build)
    | n <= 64
    , fields <- DList.toList fieldsD
    , isNothing (duplicateKey (map fst fields)) ->
        let
          slots = HashMap.fromList
            (zipWith (\i (k, d) -> (k, FieldSlot i d)) [0 ..] fields)
          decodeObj :: Decode b
          decodeObj tk ok err = case tk of
            Tokens.TkRecordOpen rec0 ->
              case runST (goObj tk rec0) of
                Left e -> err e
                Right Nothing -> fallbackDecodor parsor tk ok err
                Right (Just (b, k)) -> ok b k
            Tokens.TkErr e -> err (syntaxError e)
            _ -> failToken tk (errMismatch "object") err
          goObj
            :: Tokens.Tokens k String
            -> Tokens.TkRecord k String
            -> ST s (Either JsonError (Maybe (b, k)))
          goObj tk r0 = do
            arr <- newSmallArray n unsetSlot
            let
              loop seen = \case
                Tokens.TkRecordEnd k -> do
                  frozen <- unsafeFreezeSmallArray arr
                  build 0 seen frozen
                    (\e -> pure (Left (attachFound tk e)))
                    (\b -> pure (Right (Just (b, k))))
                Tokens.TkRecordErr e -> pure (Left (syntaxError e))
                Tokens.TkPair k v -> case HashMap.lookup k slots of
                  Just (FieldSlot idx (Dec dec)) -> dec v
                    (\val rest -> do
                      writeSmallArray arr idx val
                      let seen' = seen .|. unsafeShiftL 1 idx
                      seen' `seq` loop seen' rest)
                    (\e -> pure (Left (prefixAt (Key k) e)))
                  Nothing
                    | rejecting -> pure (Right Nothing)
                    | otherwise -> case skipTokens v of
                        Left syntax -> pure (Left (syntaxError syntax))
                        Right rest -> loop seen rest
            loop (0 :: Word64) r0
        in decodor decodeObj
  _ -> decodor (fallbackDecodor parsor)
  where
    parsor = objectParsor rejecting (objDecodorParsor obj)
{-# INLINE objectDecodor #-}

instance Functor FixedTup where
  fmap f (FixedTup n run) = FixedTup n $ \i arr ok err ->
    run i arr (\b rest -> let y = f b in y `seq` ok y rest) err
  {-# INLINE fmap #-}
instance Applicative FixedTup where
  pure b = FixedTup 0 (\_ arr ok _ -> ok b arr)
  FixedTup n0 run0 <*> FixedTup n1 run1 = FixedTup (n0 + n1) $ \i arr ok err ->
    run0 i arr
      (\f rest -> run1 (i + n0) rest
        (\x rest' -> let y = f x in y `seq` ok y rest') err)
      err
  {-# INLINE pure #-}
  {-# INLINE (<*>) #-}

instance Functor (TupDecodor a) where
  fmap f (TupDecodor fixed p) = TupDecodor (fmap f <$> fixed) (fmap f p)
  {-# INLINE fmap #-}
instance Applicative (TupDecodor a) where
  pure b = TupDecodor (Just (pure b)) (pure b)
  TupDecodor fixed0 p0 <*> TupDecodor fixed1 p1 =
    TupDecodor (liftA2 (<*>) fixed0 fixed1) (p0 <*> p1)
  {-# INLINE pure #-}
  {-# INLINE (<*>) #-}
instance Profunctor TupDecodor where
  dimap _ g = coerce . fmap g
  _ #. p = coerce p
  p .# _ = coerce p
  {-# INLINE dimap #-}
instance Choice TupDecodor where
  left' = alternate . Left
  right' = alternate . Right
instance CocartesianMonoidal TupDecodor
instance CocartesianChoice TupDecodor where
  alternate = either (fmap Left . coerce) (fmap Right . coerce)
instance DisjunctiveMonoid (TupDecodor a b) where
  falseP = TupDecodor Nothing falseP
  p >|< q = TupDecodor Nothing (tupDecodorParsor p >|< tupDecodorParsor q)
instance Distributor TupDecodor where
  manyP p = TupDecodor Nothing (manyP (tupDecodorParsor p))
instance Alternative (TupDecodor a) where
  empty = falseP
  (<|>) = (>|<)
  many = lmap repeat . manyP
  some = lmap repeat . someP
instance Alternator TupDecodor
instance JsonTup JsonDecodor TupDecodor where
  jsonElem p = TupDecodor
    (Just $ FixedTup 1 $ \i arr ok err -> case arr of
      Tokens.TkItem v -> runJsonDecodor p v ok
        (\e -> err (prefixAt (Index i) e))
      Tokens.TkArrayErr e -> err (syntaxError e)
      Tokens.TkArrayEnd _ -> err
        (JsonError [] ["at least " <> countElements (i + 1)]
          Nothing JsonMissing []))
    (jsonElem (parseViaDecodor p))
  {-# INLINE jsonElem #-}

instance Functor ObjShape where
  fmap f (ObjShape n fs build) = ObjShape n fs $ \off seen arr err ok ->
    build off seen arr err (\b -> ok $! f b)
  {-# INLINE fmap #-}
instance Applicative ObjShape where
  pure b = ObjShape 0 mempty (\_ _ _ _ ok -> ok b)
  ObjShape n0 f0 b0 <*> ObjShape n1 f1 b1 = ObjShape (n0 + n1) (f0 <> f1) $
    \off seen arr err ok ->
      b0 off seen arr err (\f ->
        b1 (off + n0) seen arr err (\x -> ok $! f x))
  liftA2 g (ObjShape n0 f0 b0) (ObjShape n1 f1 b1) =
    ObjShape (n0 + n1) (f0 <> f1) $ \off seen arr err ok ->
      b0 off seen arr err (\x ->
        b1 (off + n0) seen arr err (\y -> ok $! g x y))
  {-# INLINE pure #-}
  {-# INLINE (<*>) #-}
  {-# INLINE liftA2 #-}

objField
  :: Text
  -> JsonDecodor c d
  -> (forall r
      . Int -> Word64 -> SmallArray Exts.Any
     -> (JsonError -> r) -> (b -> r) -> r)
  -> ObjParsor a b
  -> ObjDecodor a b
objField k p build = ObjDecodor (Just (ObjShape 1 field build))
  where
    field = DList.singleton
      (Key.fromText k, Dec (\tk ok err ->
        runJsonDecodor p tk (\b rest -> ok (unsafeCoerce b) rest) err))
{-# INLINE objField #-}

instance Functor (ObjDecodor a) where
  fmap f (ObjDecodor shape p) = ObjDecodor (fmap f <$> shape) (fmap f p)
  {-# INLINE fmap #-}
instance Applicative (ObjDecodor a) where
  pure b = ObjDecodor (Just (pure b)) (pure b)
  ObjDecodor s0 p0 <*> ObjDecodor s1 p1 =
    ObjDecodor (liftA2 (<*>) s0 s1) (p0 <*> p1)
  liftA2 f (ObjDecodor s0 p0) (ObjDecodor s1 p1) =
    ObjDecodor (liftA2 (liftA2 f) s0 s1) (liftA2 f p0 p1)
  ObjDecodor s0 p0 *> ObjDecodor s1 p1 =
    ObjDecodor (liftA2 (*>) s0 s1) (p0 *> p1)
  ObjDecodor s0 p0 <* ObjDecodor s1 p1 =
    ObjDecodor (liftA2 (<*) s0 s1) (p0 <* p1)
  {-# INLINE pure #-}
  {-# INLINE (<*>) #-}
  {-# INLINE liftA2 #-}
  {-# INLINE (*>) #-}
  {-# INLINE (<*) #-}
instance Profunctor ObjDecodor where
  dimap _ g = fmap g . coerce
  lmap _ = coerce
  _ #. p = coerce p
  p .# _ = coerce p
  {-# INLINE dimap #-}
  {-# INLINE lmap #-}
  {-# INLINE (#.) #-}
  {-# INLINE (.#) #-}
instance Choice ObjDecodor where
  left' = fmap Left . coerce
  right' = fmap Right . coerce
  {-# INLINE left' #-}
  {-# INLINE right' #-}
instance CocartesianMonoidal ObjDecodor
instance CocartesianChoice ObjDecodor where
  alternate = either (fmap Left . coerce) (fmap Right . coerce)
  {-# INLINE alternate #-}
instance DisjunctiveMonoid (ObjDecodor a b) where
  falseP = ObjDecodor Nothing falseP
  p >|< q = ObjDecodor Nothing (objDecodorParsor p >|< objDecodorParsor q)
instance JsonObj JsonDecodor ObjDecodor where
  jsonDict key p = ObjDecodor Nothing (jsonDict key (parseViaDecodor p))
  k !: p = objField k p
    (\off seen arr err ok ->
      if testBit seen off
        then ok (unsafeCoerce (indexSmallArray arr off))
        else err (JsonError [] ["key " <> show k] Nothing JsonMissing []))
    (k !: parseViaDecodor p)
  k ?: p = objField k p
    (\off seen arr _ ok ->
      if testBit seen off
        then ok (Just (unsafeCoerce (indexSmallArray arr off)))
        else ok Nothing)
    (k ?: parseViaDecodor p)
  {-# INLINE (!:) #-}
  {-# INLINE (?:) #-}

-- Printing interpreters --

-- | @aeson@'s representations of JSON strings, `Value`, `Encoding` & t'Key'.
class AesonStr val where
  aesonText :: Text -> val
  aesonString :: String -> val
  -- | Render a string literal, which is rendered once.
  aesonLiteral :: Text -> val
  aesonLiteral = aesonText
  -- | Render text, or else its @aeson@ string `Encoding.Encoding'`.
  aesonEncodedText :: (Text, Encoding.Encoding' Text) -> val
  aesonEncodedText = aesonText . fst

instance AesonStr Value where
  aesonText = String
  aesonString = String . Text.pack
  {-# INLINE aesonText #-}
  {-# INLINE aesonString #-}

instance AesonStr Key where
  aesonText = Key.fromText
  aesonString = Key.fromString

instance AesonStr (Encoding.Encoding' a) where
  aesonText = Encoding.text
  aesonString = Encoding.string
  aesonLiteral = Encoding.unsafeToEncoding . Builder.byteString
    . LByteString.toStrict . Encoding.encodingToLazyByteString . Encoding.text
  aesonEncodedText = retagEncoding . snd
  {-# INLINE aesonText #-}
  {-# INLINE aesonString #-}
  {-# INLINE aesonLiteral #-}
  {-# INLINE aesonEncodedText #-}

-- | Retag an @aeson@ `Encoding.Encoding'`.
retagEncoding :: Encoding.Encoding' a -> Encoding.Encoding' b
retagEncoding = Encoding.unsafeToEncoding . Encoding.fromEncoding

{- | t'KeyPrintor' prints the key of an t'Object', which is total,
as a t'Key' or as its `Encoding.Encoding'`.
-}
newtype KeyPrintor key a b = KeyPrintor {runKeyPrintor :: a -> key}

instance Profunctor (KeyPrintor key) where
  dimap f _ (KeyPrintor render) = KeyPrintor (render . f)
instance Cochoice (KeyPrintor key) where
  unleft (KeyPrintor render) = KeyPrintor (render . Left)
  unright (KeyPrintor render) = KeyPrintor (render . Right)
instance (AesonStr key, x ~ (), y ~ ()) => IsString (KeyPrintor key x y) where
  fromString s = KeyPrintor (const literal)
    where
      literal = aesonLiteral (Text.pack s)
-- | A key's `rule` names nothing to print.
instance BackusNaurForm (KeyPrintor key a b) where
  rule _ = id
  ruleRec _ = fix
instance AesonStr key => JsonStr (KeyPrintor key) where
  jsonText = KeyPrintor aesonText
  jsonString = KeyPrintor aesonString
  jsonEncodedText encoding = withPrism encoding $ \encode _ ->
    KeyPrintor (aesonEncodedText . encode)
  -- | Literals rendered once, & printed by their index.
  jsonEnumWith indexOf table = KeyPrintor (indexArray rendered . indexOf)
    where
      rendered = arrayFromList [aesonLiteral literal | (literal, _) <- table]

-- | @aeson@'s representations of JSON values, `Value` & `Encoding`.
class AesonStr val => AesonVal val where
  aesonNull :: val
  aesonBool :: Bool -> val
  aesonNumber :: Scientific -> val
  aesonIntegral :: Integral a => (a -> Encoding) -> a -> val
  aesonDouble :: Double -> val
  aesonList :: (a -> val) -> [a] -> val
  -- | An array of two elements.
  aesonPair :: val -> val -> val
  aesonObject :: [(Key, val)] -> val
  -- | Render an object of distinct keys, folded from a map.
  aesonMap
    :: (forall k. JsonStr k => k a b)
    -> (forall r. (a -> c -> r -> r) -> r -> m -> r)
    -> (c -> val) -> m -> val
  aesonValue :: Value -> val
  -- | A key of an object, encoded once, before printing its properties.
  type AesonKey val
  -- | The properties of an object, as they're rendered.
  type AesonProps val
  aesonKey :: Key -> AesonKey val
  aesonProp :: AesonKey val -> val -> AesonProps val -> AesonProps val
  aesonPropsEmpty :: AesonProps val
  aesonProps :: AesonProps val -> val
  -- | Compile a single-shape property renderer once, when that's faster.
  aesonStaticProps
    :: [Key] -> (a -> AesonProps val -> AesonProps val) -> Maybe (a -> val)
  aesonStaticProps _ _ = Nothing
  -- | An object of a single property.
  aesonTag :: AesonKey val -> val -> val
  -- | The elements of an array, as they're rendered.
  type AesonElems val
  aesonElem :: val -> AesonElems val -> AesonElems val
  aesonElemsEmpty :: AesonElems val
  aesonElems :: AesonElems val -> val

-- | Elements of an `Encoding` array, separated by commas.
data EncodingElems = NoEncodingElems | EncodingElems Encoding

-- | Properties of an `Encoding` map, separated by commas.
data EncodingProps = NoEncodingProps | EncodingProps !Encoding

-- | Properties of an `Encoding` object, threaded with whether a prior property
-- was emitted, keeping `aesonProp` at arity 3 so GHC inlines it.
newtype EncodingBuilder = EncodingBuilder (Bool -> Encoding)

-- | Properties of a `Value` object, strictly linked without pair boxing.
data ValueProps = NoValueProps | ValueProp !Key !Value !ValueProps

keyMapFromProps :: ValueProps -> KeyMap Value
keyMapFromProps = KeyMap.fromList . toPairs
  where
    toPairs NoValueProps = []
    toPairs (ValueProp k v rest) = (k, v) : toPairs rest

-- | Collect a fixed number of `ValueProps` values into an array in one pass.
fillValueArray :: Int -> ValueProps -> Maybe (SmallArray Value)
fillValueArray len props0 = runST $ do
  marr <- newSmallArray len Null
  let
    go i NoValueProps
      | i == len = Just <$> unsafeFreezeSmallArray marr
      | otherwise = pure Nothing
    go i (ValueProp _ v rest)
      | i < len = writeSmallArray marr i v >> (go $! i + 1) rest
      | otherwise = pure Nothing
  go 0 props0

-- | Populate a pre-balanced `Map` skeleton from a `SmallArray` of values.
fillValueMap
  :: SmallArray Value -> MapInternal.Map Key Int -> MapInternal.Map Key Value
fillValueMap arr = go
  where
    go MapInternal.Tip = MapInternal.Tip
    go (MapInternal.Bin sz k idx l r) =
      let v = indexSmallArray arr idx
      in v `seq` MapInternal.Bin sz k v (go l) (go r)

-- | A pre-encoded object key, as @{"k":@ when first or @,"k":@ after another.
data EncodedKey = EncodedKey !Encoding !Encoding

encodeKey :: Key -> EncodedKey
encodeKey k = EncodedKey (bake '{') (bake ',')
  where
    quoted = LByteString.toStrict
      (Encoding.encodingToLazyByteString (Encoding.text (Key.toText k)))
    bake prefix = Encoding.unsafeToEncoding $ Builder.byteString $
      LByteString.toStrict $ Builder.toLazyByteString $
        Builder.char7 prefix <> Builder.byteString quoted <> Builder.char7 ':'

openBrace :: Encoding
openBrace = Encoding.unsafeToEncoding (Builder.char7 '{')

closeBrace :: Encoding
closeBrace = Encoding.unsafeToEncoding (Builder.char7 '}')

colon :: Encoding
colon = Encoding.unsafeToEncoding (Builder.char7 ':')

instance AesonVal Value where
  aesonNull = Null
  aesonBool = Bool
  aesonNumber = Number
  aesonIntegral _ = Number . fromIntegral
  aesonDouble = Number . fromFloatDigits
  aesonList f as = Array $ Vector.create $ do
    array <- MVector.unsafeNew (length as)
    let
      write _ [] = pure array
      write i (a : rest) =
        (MVector.unsafeWrite array i $! f a) >> write (i + 1) rest
    write 0 as
  aesonPair a b = Array $ Vector.create $ do
    array <- MVector.unsafeNew 2
    MVector.unsafeWrite array 0 a
    MVector.unsafeWrite array 1 b
    pure array
  aesonObject = Object . KeyMap.fromList
  aesonMap key fold render = Object . KeyMap.fromList . fold property []
    where
      property a c rest = let printed = render c in
        printed `seq` (runKeyPrintor key a, printed) : rest
  aesonValue = id
  type AesonKey Value = Key
  type AesonProps Value = ValueProps
  aesonKey = id
  aesonProp = ValueProp
  aesonPropsEmpty = NoValueProps
  aesonProps = Object . keyMapFromProps
  aesonStaticProps ks render = case KeyMap.coercionToMap of
    Just co | len >= 2 -> Just $ \a ->
      let props = render a NoValueProps
      in case fillValueArray len props of
        Just arr -> Object (coerceWith co (fillValueMap arr template))
        Nothing -> Object (keyMapFromProps props)
    _ -> Nothing
    where
      len = length ks
      template = Map.fromList (zip ks [0 ..])
  aesonTag key value = Object (KeyMap.singleton key value)
  type AesonElems Value = [Value]
  aesonElem = (:)
  aesonElemsEmpty = []
  -- Few elements are an array of a known size, which is allocated inline.
  aesonElems = \case
    [] -> Array Vector.empty
    [a] -> Array (Vector.singleton a)
    [a, b] -> aesonPair a b
    [a, b, c] -> Array $ Vector.create $ do
      array <- MVector.unsafeNew 3
      MVector.unsafeWrite array 0 a
      MVector.unsafeWrite array 1 b
      MVector.unsafeWrite array 2 c
      pure array
    [a, b, c, d] -> Array $ Vector.create $ do
      array <- MVector.unsafeNew 4
      MVector.unsafeWrite array 0 a
      MVector.unsafeWrite array 1 b
      MVector.unsafeWrite array 2 c
      MVector.unsafeWrite array 3 d
      pure array
    items -> aesonList id items
  {-# INLINE aesonElem #-}
  {-# INLINE aesonElemsEmpty #-}
  {-# INLINE aesonElems #-}
  {-# INLINE aesonNull #-}
  {-# INLINE aesonBool #-}
  {-# INLINE aesonNumber #-}
  {-# INLINE aesonIntegral #-}
  {-# INLINE aesonDouble #-}
  {-# INLINE aesonList #-}
  {-# INLINE aesonPair #-}
  {-# INLINE aesonObject #-}
  {-# INLINE aesonMap #-}
  {-# INLINE aesonValue #-}
  {-# INLINE aesonKey #-}
  {-# INLINE aesonProp #-}
  {-# INLINE aesonPropsEmpty #-}
  {-# INLINE aesonProps #-}
  {-# INLINE aesonTag #-}

-- | Keys are rendered once, as their quoted strings, & properties as a series.
instance AesonVal Encoding where
  aesonNull = Encoding.null_
  aesonBool = Encoding.bool
  aesonNumber = Encoding.scientific
  aesonIntegral = id
  aesonDouble = Encoding.double
  aesonList = Encoding.list
  aesonPair a b = EncodingInternal.openBracket
    EncodingInternal.>< a EncodingInternal.>< EncodingInternal.comma
    EncodingInternal.>< b EncodingInternal.>< EncodingInternal.closeBracket
  aesonObject = Encoding.pairs . foldMap (uncurry Encoding.pair)
  aesonMap key fold render m = case fold property NoEncodingProps m of
    NoEncodingProps -> Encoding.emptyObject_
    EncodingProps body ->
      openBrace EncodingInternal.>< body EncodingInternal.>< closeBrace
    where
      property a c rest =
        let encoded = retagEncoding (runKeyPrintor key a); printed = render c
        in encoded `seq` printed `seq` case rest of
          NoEncodingProps -> EncodingProps
            (encoded EncodingInternal.>< colon EncodingInternal.>< printed)
          EncodingProps tailProps -> EncodingProps
            (encoded EncodingInternal.>< colon EncodingInternal.>< printed
              EncodingInternal.>< EncodingInternal.comma
              EncodingInternal.>< tailProps)
  aesonValue = Encoding.value
  type AesonKey Encoding = EncodedKey
  type AesonProps Encoding = EncodingBuilder
  aesonKey = encodeKey
  aesonProp (EncodedKey first next) value (EncodingBuilder rest) =
    EncodingBuilder $ \hasPrev ->
      (if hasPrev then next else first)
        EncodingInternal.>< value
        EncodingInternal.>< rest True
  aesonPropsEmpty = EncodingBuilder $ \case
    True -> closeBrace
    False -> Encoding.emptyObject_
  aesonProps (EncodingBuilder props) = props False
  aesonStaticProps _ _ = Nothing
  {-# INLINE aesonStaticProps #-}
  aesonTag (EncodedKey first _) value =
    first EncodingInternal.>< value EncodingInternal.>< closeBrace
  type AesonElems Encoding = EncodingElems
  aesonElem value = \case
    NoEncodingElems -> EncodingElems value
    EncodingElems rest ->
      EncodingElems (value EncodingInternal.>< EncodingInternal.comma
        EncodingInternal.>< rest)
  aesonElemsEmpty = NoEncodingElems
  aesonElems = \case
    NoEncodingElems -> Encoding.emptyArray_
    EncodingElems items -> EncodingInternal.openBracket
      EncodingInternal.>< items
      EncodingInternal.>< EncodingInternal.closeBracket
  {-# INLINE aesonElem #-}
  {-# INLINE aesonElemsEmpty #-}
  {-# INLINE aesonElems #-}
  {-# INLINE aesonNull #-}
  {-# INLINE aesonBool #-}
  {-# INLINE aesonNumber #-}
  {-# INLINE aesonIntegral #-}
  {-# INLINE aesonDouble #-}
  {-# INLINE aesonList #-}
  {-# INLINE aesonPair #-}
  {-# INLINE aesonObject #-}
  {-# INLINE aesonMap #-}
  {-# INLINE aesonValue #-}
  {-# INLINE aesonKey #-}
  {-# INLINE aesonProp #-}
  {-# INLINE aesonPropsEmpty #-}
  {-# INLINE aesonProps #-}
  {-# INLINE aesonTag #-}

{- | t'JsonPrintor' `printorCheck`s a value to print it or locate a failure.
A `printorTotal` printor prints every value, so it `printorRender`s it
without checking. Totality is determined through `rule`s, assuming those
being determined are total. It's always taken lazily, as
@\\rules -> printorTotal p rules@, so that building a recursive printor
doesn't force itself.
-}
data JsonPrintor val a b = JsonPrintor
  { printorTotal :: !(Set String -> Bool)
  , printorRender :: !(a -> val)
  , printorCheck :: !(a -> Either JsonError val)
  }

runJsonPrintor :: JsonPrintor val a b -> a -> Either JsonError val
runJsonPrintor p
  | printorTotal p Set.empty = Right . printorRender p
  | otherwise = printorCheck p
{-# INLINE runJsonPrintor #-}

-- | A total t'JsonPrintor'.
printing :: (a -> val) -> JsonPrintor val a b
printing render = JsonPrintor (const True) render (Right . render)
{-# INLINE printing #-}

{- | A partial t'JsonPrintor', rendering what it checks,
or else null, as `jsonPrint` does.
-}
trying :: AesonVal val => (a -> Either JsonError val) -> JsonPrintor val a b
trying check =
  JsonPrintor (const False) (either (\_ -> aesonNull) id . check) check

{- | t'TupPrintor' prints the elements of a JSON array,
counted to locate a failure of a later element.
-}
data TupPrintor val a b = TupPrintor
  { tupPrintorTotal :: !(Set String -> Bool)
  , tupPrintorRender :: !(a -> AesonElems val -> AesonElems val)
  , tupPrintorCheck :: !(a -> Elements val)
  }

-- | Render a single element, before the rest.
renderElement
  :: AesonVal val => (a -> val) -> a -> AesonElems val -> AesonElems val
renderElement render a rest =
  let printed = render a in printed `seq` aesonElem printed rest
{-# INLINE renderElement #-}

-- | Printed elements, counted to locate a failure of a later element.
newtype Elements val = Elements (Either JsonError (Int, DList val))
instance Semigroup (Elements val) where
  Elements (Right (count0, elements0)) <> Elements later = Elements $
    case later of
      Right (count1, elements1) ->
        Right (count0 + count1, elements0 <> elements1)
      Left err -> Left $ case jsonErrorPath err of
        Index i : path -> err {jsonErrorPath = Index (i + count0) : path}
        _ -> err
  failure <> _ = failure
instance Monoid (Elements val) where
  mempty = Elements (Right (0, mempty))

{- | t'ObjPrintor' writes keys of an t'Object'.
Its keys are known before printing, so overlapping keys are found once,
unless it writes the rest of the properties, whose keys are checked.
-}
data ObjPrintor val a b = ObjPrintor
  { objPrintorShapes :: [[Key]]
  , objPrintorRest :: !Bool
  , objPrintorTotal :: !(Set String -> Bool)
  , objPrintorRender :: !(a -> AesonProps val -> AesonProps val)
  , objPrintorCheck :: !(a -> Either JsonError [(Key, val)])
  }

printDuplicate :: Key -> Either JsonError a
printDuplicate key = jsonMissing ("key " <> showKey key <> " twice") Nothing

instance Functor (JsonPrintor val a) where
  fmap _ (JsonPrintor total render check) = JsonPrintor total render check
  {-# INLINE fmap #-}
{- | A printor's results are phantom, so that `Witherable.mapMaybe`,
like `fmap`, keeps it, as @mapMaybe = dimapMaybe Just@ would observably,
but keeping its totality.
-}
instance Witherable.Filterable (JsonPrintor val a) where
  mapMaybe _ = coerce
instance AesonVal val => Filtrator (JsonPrintor val)
instance Profunctor (JsonPrintor val) where
  dimap f _ (JsonPrintor total render check) =
    JsonPrintor total (\a -> render $! f a) (check . f)
  _ #. p = coerce p
  p .# _ = coerce p
  {-# INLINE dimap #-}
  {-# INLINE (#.) #-}
  {-# INLINE (.#) #-}
instance Cochoice (JsonPrintor val) where
  unleft (JsonPrintor total render check) =
    JsonPrintor total (render . Left) (check . Left)
  unright (JsonPrintor total render check) =
    JsonPrintor total (render . Right) (check . Right)
  {-# INLINE unleft #-}
  {-# INLINE unright #-}
instance CocartesianMonoidal (JsonPrintor val) where
  zeroP = JsonPrintor (const True) absurd absurd
  p >+< q = JsonPrintor
    (\rules -> printorTotal p rules && printorTotal q rules)
    (either (printorRender p) (printorRender q))
    (either (printorCheck p) (printorCheck q))
  {-# INLINE zeroP #-}
  {-# INLINE (>+<) #-}
instance AesonVal val => Choice (JsonPrintor val) where
  left' p = trying (either (printorCheck p) (\_ -> jsonUnexpected Nothing))
  right' p = trying (either (\_ -> jsonUnexpected Nothing) (printorCheck p))
  {-# INLINE left' #-}
  {-# INLINE right' #-}
instance AesonVal val => CocartesianChoice (JsonPrintor val)
instance AesonVal val => DisjunctiveMonoid (JsonPrintor val a b) where
  falseP = trying (\_ -> jsonUnexpected Nothing)
  p >|< q = JsonPrintor
    (\rules -> printorTotal p rules || printorTotal q rules)
    (\a -> either (\_ -> printorRender q a) id (printorCheck p a))
    (\a -> case printorCheck p a of
      Left err1 -> onFailure (jsonOrElse err1) (printorCheck q a)
      success -> success)
{- | A `rule` labels its failures with its display name.
Its totality assumes the rules being determined are total,
by induction on the values printed.
-}
instance BackusNaurForm (JsonPrintor val a b) where
  rule name p = p
    { printorTotal = \rules ->
        Set.member name rules || printorTotal p (Set.insert name rules)
    , printorCheck = onFailure (jsonRelabel (unqualified name)) . printorCheck p
    }
  ruleRec name f = fix (rule name . f)
  {-# INLINE rule #-}

instance (AesonStr val, x ~ (), y ~ ()) => IsString (JsonPrintor val x y) where
  fromString s = printing (const literal)
    where
      literal = aesonLiteral (Text.pack s)
instance AesonStr val => JsonStr (JsonPrintor val) where
  jsonText = printing aesonText
  {-# INLINE jsonText #-}
  jsonString = printing aesonString
  jsonEncodedText encoding = withPrism encoding $ \encode _ ->
    printing (aesonEncodedText . encode)
  -- | Literals rendered once, & printed by their index.
  jsonEnumWith indexOf table = printing (indexArray rendered . indexOf)
    where
      rendered = arrayFromList [aesonLiteral literal | (literal, _) <- table]
  {-# INLINE jsonString #-}
  {-# INLINE jsonEncodedText #-}
  {-# INLINE jsonEnumWith #-}
instance AesonVal val => JsonVal (JsonPrintor val) where
  jsonNull = printing (const aesonNull)
  -- | As the default, but rendering without an `Either` for every value.
  jsonNullable p = JsonPrintor
    (\rules -> printorTotal p rules)
    (maybe aesonNull (printorRender p))
    (maybe (Right aesonNull) (printorCheck p))
  jsonBool = printing aesonBool
  {-# INLINE jsonBool #-}
  jsonNumber = printing aesonNumber
  jsonInt = printing (aesonIntegral Encoding.int)
  {-# INLINE jsonInt #-}
  jsonInt8 = printing (aesonIntegral Encoding.int8)
  jsonInt16 = printing (aesonIntegral Encoding.int16)
  jsonInt32 = printing (aesonIntegral Encoding.int32)
  jsonInt64 = printing (aesonIntegral Encoding.int64)
  jsonWord = printing (aesonIntegral Encoding.word)
  jsonWord8 = printing (aesonIntegral Encoding.word8)
  jsonWord16 = printing (aesonIntegral Encoding.word16)
  jsonWord32 = printing (aesonIntegral Encoding.word32)
  jsonWord64 = printing (aesonIntegral Encoding.word64)
  jsonInteger = printing (aesonIntegral Encoding.integer)
  jsonNatural = printing (aesonIntegral (Encoding.integer . toInteger))
  jsonDouble = printing aesonDouble
  jsonValue = printing aesonValue
  jsonArray p = JsonPrintor
    (\rules -> printorTotal p rules)
    render
    (\as -> if printorTotal p Set.empty
      then Right (render as)
      else aesonList id <$>
        zipWithM (\i a -> jsonAt (Index i) (printorCheck p a)) [0 ..] as)
    where
      render = aesonList (printorRender p)
  {-# INLINE jsonArray #-}
  -- | As the default, but rendering an array of two elements directly.
  jsonPair p q = JsonPrintor
    (\rules -> printorTotal p rules && printorTotal q rules)
    render
    (\(a, c) -> aesonPair
      <$> jsonAt (Index 0) (printorCheck p a)
      <*> jsonAt (Index 1) (printorCheck q c))
    where
      render (a, c) =
        let x = printorRender p a; y = printorRender q c
        in x `seq` y `seq` aesonPair x y
  {-# INLINE jsonPair #-}
  -- | As the default, but rendering its one property directly.
  jsonTag k p = JsonPrintor
    (\rules -> printorTotal p rules)
    (\a -> let printed = printorRender p a
      in printed `seq` aesonTag key printed)
    (fmap (aesonTag key) . jsonAt (Key (Key.fromText k)) . printorCheck p)
    where
      key = aesonKey @val (Key.fromText k)
  {-# INLINE jsonTag #-}
  jsonMap key = printDistinct Map.foldrWithKey key
  jsonHashMap key = printDistinct HashMap.foldrWithKey key
  jsonTuple = printTuple
  {-# INLINE jsonTuple #-}
  jsonObject obj = case
    foldr ((<|>) . duplicateKey) Nothing (objPrintorShapes printor) of
    Just key -> trying (\_ -> printDuplicate key)
    Nothing
      | objPrintorRest printor -> trying $ \a -> do
          props <- objPrintorCheck printor a
          maybe (Right (aesonObject props)) printDuplicate
            (duplicateKey (map fst props))
      | otherwise -> JsonPrintor
        (\rules -> objPrintorTotal printor rules)
        renderObject
        (fmap aesonObject . objPrintorCheck printor)
        where
          renderObject = fromMaybe
            (\a -> aesonProps
              (objPrintorRender printor a (aesonPropsEmpty @val)))
            (case objPrintorShapes printor of
              [ks] -> aesonStaticProps ks (objPrintorRender printor)
              _ -> Nothing)
    where
      printor = obj @(ObjPrintor val)
  -- | The properties which a strict object rejects are never printed.
  jsonObjectStrict obj = jsonObject obj
  {-# INLINE jsonNull #-}
  {-# INLINE jsonNullable #-}
  {-# INLINE jsonNumber #-}
  {-# INLINE jsonInt8 #-}
  {-# INLINE jsonInt16 #-}
  {-# INLINE jsonInt32 #-}
  {-# INLINE jsonInt64 #-}
  {-# INLINE jsonWord #-}
  {-# INLINE jsonWord8 #-}
  {-# INLINE jsonWord16 #-}
  {-# INLINE jsonWord32 #-}
  {-# INLINE jsonWord64 #-}
  {-# INLINE jsonInteger #-}
  {-# INLINE jsonNatural #-}
  {-# INLINE jsonDouble #-}
  {-# INLINE jsonValue #-}
  {-# INLINE jsonMap #-}
  {-# INLINE jsonHashMap #-}
  {-# INLINE jsonObject #-}
  {-# INLINE jsonObjectStrict #-}

instance Functor (TupPrintor val a) where
  fmap _ (TupPrintor total render check) = TupPrintor total render check
  {-# INLINE fmap #-}
instance Applicative (TupPrintor val a) where
  pure _ = TupPrintor (const True) (\_ rest -> rest) mempty
  p <*> q = TupPrintor
    (\rules -> tupPrintorTotal p rules && tupPrintorTotal q rules)
    (\a rest -> tupPrintorRender p a $! tupPrintorRender q a rest)
    (tupPrintorCheck p <> tupPrintorCheck q)
  liftA2 f p q = fmap f p <*> q
  p *> q = fmap (\_ b -> b) p <*> q
  p <* q = fmap const p <*> q
  {-# INLINE pure #-}
  {-# INLINE (<*>) #-}
  {-# INLINE liftA2 #-}
  {-# INLINE (*>) #-}
  {-# INLINE (<*) #-}
instance Profunctor (TupPrintor val) where
  dimap f _ (TupPrintor total render check) = TupPrintor total
    (\a rest -> let b = f a in b `seq` render b rest) (check . f)
  {-# INLINE dimap #-}
  lmap f = dimap f id
  {-# INLINE lmap #-}
  _ #. p = coerce p
  p .# _ = coerce p
instance CocartesianMonoidal (TupPrintor val) where
  zeroP = TupPrintor (const True) absurd absurd
  p >+< q = TupPrintor
    (\rules -> tupPrintorTotal p rules && tupPrintorTotal q rules)
    (\e rest -> case e of
      Left a -> tupPrintorRender p a rest
      Right b -> tupPrintorRender q b rest)
    (either (tupPrintorCheck p) (tupPrintorCheck q))
instance Distributor (TupPrintor val) where
  manyP p = TupPrintor
    (\rules -> tupPrintorTotal p rules)
    (\as rest -> foldr (\a printed -> tupPrintorRender p a $! printed) rest as)
    (foldMap (tupPrintorCheck p))
  optionalP p = TupPrintor
    (\rules -> tupPrintorTotal p rules)
    (\ma rest -> maybe rest (\a -> tupPrintorRender p a rest) ma)
    (foldMap (tupPrintorCheck p))
-- | `optionP` omits its default.
instance AesonVal val => Alternative (TupPrintor val a) where
  empty = falseP
  (<|>) = (>|<)
  many = lmap repeat . manyP
  some = lmap repeat . someP
instance AesonVal val => Alternator (TupPrintor val) where
  optionP def p = pureP def >|< p
instance AesonVal val => Choice (TupPrintor val) where
  left' = alternate . Left
  right' = alternate . Right
unprintable :: Elements val
unprintable = Elements (jsonUnexpected Nothing)

-- | A partial t'TupPrintor', rendering what it checks, or else nothing.
tupTrying :: AesonVal val => (a -> Elements val) -> TupPrintor val a b
tupTrying check = TupPrintor (const False)
  (\a rest -> case check a of
    Elements (Right (_, items)) -> prependElems items rest
    Elements (Left _) -> rest)
  check

-- | Render checked elements before others.
prependElems :: AesonVal val => DList val -> AesonElems val -> AesonElems val
prependElems items rest = foldr aesonElem rest items

instance AesonVal val => CocartesianChoice (TupPrintor val) where
  alternate = \case
    Left p -> tupTrying (either (tupPrintorCheck p) (\_ -> unprintable))
    Right p -> tupTrying (either (\_ -> unprintable) (tupPrintorCheck p))
instance AesonVal val => DisjunctiveMonoid (TupPrintor val a b) where
  falseP = tupTrying (\_ -> unprintable)
  p >|< q = TupPrintor
    (\rules -> tupPrintorTotal p rules || tupPrintorTotal q rules)
    (\a rest -> case tupPrintorCheck p a of
      Elements (Right (_, items)) -> prependElems items rest
      Elements (Left _) -> tupPrintorRender q a rest)
    (\a -> case (tupPrintorCheck p a, tupPrintorCheck q a) of
      (Elements (Left err0), Elements (Left err1)) ->
        Elements (Left (jsonOrElse err0 err1))
      (Elements (Left _), printed) -> printed
      (printed, _) -> printed)

instance AesonVal val => JsonTup (JsonPrintor val) (TupPrintor val) where
  {-# SPECIALISE instance JsonTup (JsonPrintor Value) (TupPrintor Value) #-}
  {-# SPECIALISE instance
    JsonTup (JsonPrintor Encoding) (TupPrintor Encoding) #-}
  jsonElem p = TupPrintor
    (\rules -> printorTotal p rules)
    (renderElement (printorRender p))
    (\a -> Elements $ (\printed -> (1, pure printed))
      <$> jsonAt (Index 0) (printorCheck p a))
  {-# INLINE jsonElem #-}

instance Functor (ObjPrintor val a) where
  fmap _ (ObjPrintor keys rest total render check) =
    ObjPrintor keys rest total render check
  {-# INLINE fmap #-}
instance Applicative (ObjPrintor val a) where
  pure _ = ObjPrintor [[]] False (const True) (\_ rest -> rest) (\_ -> Right [])
  ObjPrintor keys0 rest0 total0 render0 check0
    <*> ObjPrintor keys1 rest1 total1 render1 check1 = ObjPrintor
      (liftA2 (<>) keys0 keys1)
      (rest0 || rest1)
      (\rules -> total0 rules && total1 rules)
      (\a rest -> render0 a $! render1 a rest)
      (\a -> (<>) <$> check0 a <*> check1 a)
  liftA2 f p q = fmap f p <*> q
  p *> q = fmap (\_ b -> b) p <*> q
  p <* q = fmap const p <*> q
  {-# INLINE pure #-}
  {-# INLINE (<*>) #-}
  {-# INLINE liftA2 #-}
  {-# INLINE (*>) #-}
  {-# INLINE (<*) #-}
instance Profunctor (ObjPrintor val) where
  dimap f _ (ObjPrintor keys rest total render check) = ObjPrintor keys rest
    total (\a props -> let b = f a in b `seq` render b props) (check . f)
  lmap f = dimap f id
  _ #. p = coerce p
  p .# _ = coerce p
  {-# INLINE dimap #-}
  {-# INLINE lmap #-}
  {-# INLINE (#.) #-}
  {-# INLINE (.#) #-}
instance AesonVal val => Choice (ObjPrintor val) where
  left' = alternate . Left
  right' = alternate . Right
  {-# INLINE left' #-}
  {-# INLINE right' #-}
instance CocartesianMonoidal (ObjPrintor val) where
  zeroP = ObjPrintor [] False (const True) absurd absurd
  p >+< q = ObjPrintor
    (objPrintorShapes p <> objPrintorShapes q)
    (objPrintorRest p || objPrintorRest q)
    (\rules -> objPrintorTotal p rules && objPrintorTotal q rules)
    (\e props -> case e of
      Left a -> objPrintorRender p a props
      Right b -> objPrintorRender q b props)
    (either (objPrintorCheck p) (objPrintorCheck q))
  {-# INLINE zeroP #-}
  {-# INLINE (>+<) #-}
instance AesonVal val => CocartesianChoice (ObjPrintor val) where
  alternate = \case
    Left p -> objTrying p
      (either (objPrintorCheck p) (\_ -> jsonUnexpected Nothing))
    Right p -> objTrying p
      (either (\_ -> jsonUnexpected Nothing) (objPrintorCheck p))
  {-# INLINE alternate #-}
instance AesonVal val => DisjunctiveMonoid (ObjPrintor val a b) where
  falseP = ObjPrintor [] False (const False) (\_ props -> props)
    (\_ -> jsonUnexpected Nothing)
  p >|< q = ObjPrintor
    (objPrintorShapes p <> objPrintorShapes q)
    (objPrintorRest p || objPrintorRest q)
    (\rules -> objPrintorTotal p rules || objPrintorTotal q rules)
    (\a props -> either (\_ -> objPrintorRender q a props)
      (`prependProps` props) (objPrintorCheck p a))
    (\a -> case objPrintorCheck p a of
      Left err -> onFailure (jsonOrElse err) (objPrintorCheck q a)
      success -> success)

-- | A partial t'ObjPrintor' of another's shapes, rendering what it checks.
objTrying
  :: AesonVal val
  => ObjPrintor val x y
  -> (a -> Either JsonError [(Key, val)]) -> ObjPrintor val a b
objTrying p check = ObjPrintor (objPrintorShapes p) (objPrintorRest p)
  (const False)
  (\a props -> either (\_ -> props) (`prependProps` props) (check a))
  check

-- | Render checked properties before others, encoding their keys.
prependProps
  :: forall val. AesonVal val
  => [(Key, val)] -> AesonProps val -> AesonProps val
prependProps props rest =
  foldr (\(key, value) -> aesonProp (aesonKey @val key) value) rest props

instance AesonVal val => JsonObj (JsonPrintor val) (ObjPrintor val) where
  {-# SPECIALISE instance JsonObj (JsonPrintor Value) (ObjPrintor Value) #-}
  {-# SPECIALISE instance
    JsonObj (JsonPrintor Encoding) (ObjPrintor Encoding) #-}
  jsonDict key p = ObjPrintor [[]] True
    (\rules -> printorTotal p rules)
    (\entries rest -> foldr
      (\(a, c) props -> renderProperty (aesonKey @val (keyOf a)) p c props)
      rest entries)
    (traverse (\(a, c) -> let k = keyOf a in
      (k,) <$> jsonAt (Key k) (printorCheck p c)))
    where
      keyOf = runKeyPrintor key
  k !: p = ObjPrintor [[key]] False
    (\rules -> printorTotal p rules)
    (renderProperty encodedKey p)
    (printProperty key p)
    where
      key = Key.fromText k
      encodedKey = aesonKey @val key
  k ?: p = ObjPrintor [[key]] False
    (\rules -> printorTotal p rules)
    (\ma rest -> maybe rest (\a -> renderProperty encodedKey p a rest) ma)
    (maybe (Right []) (printProperty key p))
    where
      key = Key.fromText k
      encodedKey = aesonKey @val key
  {-# INLINE jsonDict #-}
  {-# INLINE (!:) #-}
  {-# INLINE (?:) #-}

{- | Print an array of elements. Outside the `JsonVal` instance, so that
the instance's specializations needn't break their recursion through
`jsonTuple` itself, which would stop it from inlining.
-}
printTuple
  :: forall val a b. AesonVal val
  => (forall q. JsonTup (JsonPrintor val) q => q a b) -> JsonPrintor val a b
printTuple tup = case tup @(TupPrintor val) of
  -- The grammar's printor, instantiated once, rather than in each field.
  TupPrintor total render check -> JsonPrintor
    (\rules -> total rules)
    (\a -> aesonElems (render a (aesonElemsEmpty @val)))
    (\a -> case check a of
      Elements printed -> aesonList id . toList . snd <$> printed)
{-# INLINE printTuple #-}

-- | Print the properties of a map, whose keys are distinct, as an object.
printDistinct
  :: AesonVal val
  => (forall r. (a -> c -> r -> r) -> r -> m -> r)
  -> (forall k. JsonStr k => k a b)
  -> JsonPrintor val c d -> JsonPrintor val m n
printDistinct fold key p = JsonPrintor
  (\rules -> printorTotal p rules)
  (aesonMap key fold (printorRender p))
  (fmap aesonObject . fold check (Right []))
  where
    keyOf = runKeyPrintor key
    check a c rest = (:) . (k,) <$> jsonAt (Key k) (printorCheck p c) <*> rest
      where
        k = keyOf a

renderProperty
  :: AesonVal val
  => AesonKey val -> JsonPrintor val a b -> a -> AesonProps val
  -> AesonProps val
renderProperty key p a rest =
  let printed = printorRender p a in printed `seq` aesonProp key printed rest
{-# INLINE renderProperty #-}

printProperty
  :: Key -> JsonPrintor val a b -> a -> Either JsonError [(Key, val)]
printProperty key p a =
  (\printed -> [(key, printed)]) <$> jsonAt (Key key) (printorCheck p a)

-- Types of JSON --

{- | The type of JSON values, which a grammar describes,
of rules by their names, in a t'Bnf', as `jsonType` describes them.
It's the union of its alternatives, so that `falseP` is the type of
no values.
-}
data JsonType
  = JsonRule String -- ^ the type of a rule, by its name
  | JsonNull -- ^ @null@
  | JsonBoolean -- ^ @true@ or @false@
  | JsonNumber -- ^ numbers
  | JsonString -- ^ strings
  | JsonLiteral Text -- ^ a string
  | JsonSubtype JsonType -- ^ some values of a type
  | JsonArray JsonElements -- ^ arrays of elements
  | JsonObject [JsonProperty] -- ^ objects of properties
  | JsonUnion [JsonType] -- ^ values of any of some types
  deriving stock (Eq, Ord, Show, Read)

-- | The `JsonElements` of a `JsonArray` are the `KleeneStarAlgebra` generated by `JsonType`.
data JsonElements
  = JsonElement JsonType -- ^ an element
  | JsonElements JsonElements -- ^ elements, repeated any number of times
  | JsonElements1 JsonElements -- ^ elements, repeated at least once
  | JsonElementsOpt JsonElements -- ^ elements, or none
  | JsonElementsTup [JsonElements] -- ^ elements, in sequence
  | JsonElementsAlt [JsonElements] -- ^ elements, any of some alternatives
  deriving stock (Eq, Ord, Show, Read)

-- | A property of a `JsonObject`.
data JsonProperty
  = JsonProperty Text Bool JsonType
  -- ^ a property, by its key, which is optional or not
  | JsonDict JsonType JsonType
  -- ^ the rest of the properties, by the types of their keys & values
  deriving stock (Eq, Ord, Show, Read)

instance DisjunctiveMonoid JsonType where
  falseP = JsonUnion []
  a >|< b = jsonUnion [a, b]

-- | A union, of the alternatives of some types.
jsonUnion :: [JsonType] -> JsonType
jsonUnion types = case nub (concatMap flatten types) of
  [t] -> t
  ts -> JsonUnion ts
  where
    flatten = \case
      JsonUnion ts -> ts
      t -> [t]

jsonSubtype :: JsonType -> JsonType
jsonSubtype = \case
  JsonUnion [] -> falseP
  t@(JsonSubtype _) -> t
  t -> JsonSubtype t

instance Semigroup JsonElements where
  JsonElementsAlt [] <> _ = falseP
  _ <> JsonElementsAlt [] = falseP
  JsonElements a <> b | a == b = plusK a
  a <> JsonElements b | a == b = plusK a
  a <> b = case (flatten a, flatten b) of
    (Just as, Just bs) -> case as <> bs of
      [els] -> els
      els -> JsonElementsTup els
    _ -> falseP
    where
      -- Sequenced elements, or none, for no sequence of elements.
      flatten = \case
        JsonElementsAlt [] -> Nothing
        JsonElementsTup els -> Just els
        els -> Just [els]
instance Monoid JsonElements where
  mempty = JsonElementsTup []
instance DisjunctiveMonoid JsonElements where
  falseP = JsonElementsAlt []
  a >|< b | a == b = a
  JsonElementsAlt [] >|< b = b
  a >|< JsonElementsAlt [] = a
  JsonElements1 a >|< JsonElementsTup [] = starK a
  JsonElementsTup [] >|< JsonElements1 b = starK b
  a >|< JsonElementsTup [] = optK a
  JsonElementsTup [] >|< b = optK b
  a >|< b = case nub (flatten a <> flatten b) of
    [els] -> els
    alts -> JsonElementsAlt alts
    where
      flatten = \case
        JsonElementsAlt alts -> alts
        els -> [els]
instance KleeneStarAlgebra JsonElements where
  starK = \case
    JsonElementsAlt [] -> mempty
    JsonElementsTup [] -> mempty
    els -> JsonElements els
  plusK = \case
    JsonElementsAlt [] -> falseP
    JsonElementsTup [] -> mempty
    els -> JsonElements1 els
  optK = \case
    JsonElementsAlt [] -> mempty
    JsonElementsTup [] -> mempty
    JsonElements1 els -> starK els
    els@(JsonElements _) -> els
    els@(JsonElementsOpt _) -> els
    els -> JsonElementsOpt els

{- | The type of the JSON of a type, by its rules, which are named
by their qualified names.

>>> jsonType (type Bool)
Bnf {startBnf = JsonBoolean, rulesBnf = fromList []}
>>> jsonType (Maybe Ordering)
Bnf {startBnf = JsonUnion [JsonNull,JsonRule "GHC.Types.Ordering"], rulesBnf = fromList [("GHC.Types.Ordering",JsonUnion [JsonLiteral "LT",JsonLiteral "EQ",JsonLiteral "GT"])]}
-}
jsonType :: forall (a :: Type) -> Json a => Bnf JsonType
jsonType a = Bnf start (Set.fromList (Map.toList rules))
  where
    JsonTypor typed = json @a @JsonTypor
    (start, rules) = runState (runReaderT typed Map.empty) Map.empty

{- | Type the JSON of types, in TypeScript, as a declaration of each rule
of their types, named by its unqualified name, or else its qualified name,
which `jsonTsPut` puts.

>>> jsonTsDeclarations (type '[Maybe Ordering])
[TypeAliasDeclaration [ExportKeyword] "Ordering" [] (UnionType [LiteralType (TextLiteral "LT"),LiteralType (TextLiteral "EQ"),LiteralType (TextLiteral "GT")])]
-}
jsonTsDeclarations :: forall (as :: [Type]) -> All Json as => [TsDeclaration]
jsonTsDeclarations as = tsDeclarations $ hcollapse
  (hcpure (Proxy @Json) root :: NP (K (Bnf JsonType)) as)
  where
    root :: forall a. Json a => K (Bnf JsonType) a
    root = K (jsonType (type a))

{- | Put the TypeScript declarations of the JSON of types to a handle,
like a @.ts@ file.

>>> jsonTsPut (type '[Maybe Ordering]) stdout
export type Ordering = "LT" | "EQ" | "GT";
-}
jsonTsPut :: forall (as :: [Type]) -> All Json as => Handle -> IO ()
jsonTsPut as handle = case (parsecResult printed, parsecResult source) of
  (Nothing, _) -> unprinted "tokens" printed
  (_, Nothing) -> unprinted "characters" source
  _ -> hPutStr handle (toList (parsecStream source))
  where
    -- Printed into sequences, which grow at their ends in constant time.
    printed = unparsecG tsGrammar (jsonTsDeclarations as) (Seq.empty @TsToken)
    source =
      unparsecG tsTokensGrammar (toList (parsecStream printed)) (Seq.empty @Char)
    unprinted layer stage = ioError $ userError $
      "jsonTsPut: cannot print " <> layer <> " at "
      <> show (parsecOffset stage) <> ", expecting "
      <> show (parsecExpect (parsecFailure stage))

{- | t'JsonTypor' types the JSON of a grammar, reading the rules being typed
which are unguarded by an array, object or tuple, each noting whether it's
been unrolled, & updating the rules & their types.
-}
newtype JsonTypor a b = JsonTypor (Typing JsonType)

-- | The elements of tuples, which `>*<` sequences.
newtype TupTypor a b = TupTypor
  {runTupTypor :: Ap Typing JsonElements}

-- | Alternative shapes of objects, which `>*<` concatenates.
newtype ObjTypor a b = ObjTypor
  {runObjTypor :: Ap Typing (Ap [] [JsonProperty])}

type Typing = ReaderT (Map String Bool) (State (Map String JsonType))

{- | Type a rule once, so that every other occurrence of it, recursive or
not, is a `JsonRule`. Its type is reserved, as `falseP`, while it's typed.
An unguarded occurrence is its least fixpoint instead, unrolled once,
so that a rule of a rule is the rule, & a rule recurring unguarded
contributes `falseP`, since JSON values are finite.
-}
typeRule :: String -> JsonTypor a b -> JsonTypor c d
typeRule key (JsonTypor body) = JsonTypor $ do
  unguarded <- ask
  typed <- lift get
  case (Map.lookup key unguarded, Map.member key typed) of
    (Just True, _) -> pure falseP
    (Just False, _) -> local (Map.insert key True) body
    (Nothing, True) -> pure (JsonRule key)
    (Nothing, False) -> do
      lift (modify (Map.insert key falseP))
      ruleType <- local (Map.insert key False) body
      lift (modify (Map.insert key ruleType))
      pure (JsonRule key)

guarded :: Typing a -> Typing a
guarded = local (const Map.empty)

typing :: JsonType -> JsonTypor a b
typing = JsonTypor . pure

deriving via Grammor (Typing JsonType) a
  instance Functor (JsonTypor a)
deriving via Grammor (Typing JsonType)
  instance Profunctor JsonTypor
deriving via Grammor (Typing JsonType)
  instance Choice JsonTypor
-- | A partial isomorphism, like `?<`, matches a `JsonSubtype`.
instance Cochoice JsonTypor where
  unleft (JsonTypor t) = JsonTypor (jsonSubtype <$> t)
  unright (JsonTypor t) = JsonTypor (jsonSubtype <$> t)
instance Witherable.Filterable (JsonTypor a) where
  mapMaybe = dimapMaybe Just
instance Filtrator JsonTypor
instance CocartesianMonoidal JsonTypor
instance CocartesianChoice JsonTypor where
  alternate = either coerce coerce
instance DisjunctiveMonoid (JsonTypor a b) where
  falseP = typing falseP
  JsonTypor t0 >|< JsonTypor t1 = JsonTypor (liftA2 (>|<) t0 t1)
instance BackusNaurForm (JsonTypor a b) where
  rule = typeRule
  ruleRec name f = rule name (f (typeRule name falseP))
instance (x ~ (), y ~ ()) => IsString (JsonTypor x y) where
  fromString = typing . JsonLiteral . Text.pack
instance JsonStr JsonTypor where
  jsonText = typing JsonString
  jsonEnumWith _ table =
    typing (jsonUnion [JsonLiteral literal | (literal, _) <- table])
instance JsonVal JsonTypor where
  jsonNull = typing JsonNull
  jsonBool = typing JsonBoolean
  jsonNumber = typing JsonNumber
  jsonTuple tup = JsonTypor (tuple <$> getAp (runTupTypor tup))
    where
      tuple = \case
        JsonElementsAlt [] -> falseP
        els -> JsonArray els
  jsonObject obj = JsonTypor (objects <$> getAp (runObjTypor obj))
    where
      objects (Ap shapes) = jsonUnion (map object shapes)
      object props
        | length (nub keys) == length keys = JsonObject props
        | otherwise = falseP
        where
          keys = [key | JsonProperty key _ _ <- props]

deriving via Grammor (Ap Typing JsonElements) a
  instance Functor (TupTypor a)
deriving via Grammor (Ap Typing JsonElements) a
  instance Applicative (TupTypor a)
deriving via Grammor (Ap Typing JsonElements)
  instance Profunctor TupTypor
instance CocartesianMonoidal TupTypor
instance Choice TupTypor where
  left' = coerce
  right' = coerce
instance CocartesianChoice TupTypor where
  alternate = either coerce coerce
instance DisjunctiveMonoid (TupTypor a b) where
  falseP = TupTypor (pure falseP)
  TupTypor s0 >|< TupTypor s1 = TupTypor (liftA2 (>|<) s0 s1)
-- | `manyP` is a repetition of elements, `starK`.
instance Distributor TupTypor where
  manyP (TupTypor s) = TupTypor (starK <$> s)
instance Alternative (TupTypor a) where
  empty = falseP
  (<|>) = (>|<)
  many = lmap repeat . manyP
  some = lmap repeat . someP
instance Alternator TupTypor
instance JsonTup JsonTypor TupTypor where
  jsonElem (JsonTypor t) = TupTypor (Ap (single <$> guarded t))
    where
      single = \case
        JsonUnion [] -> falseP
        ty -> JsonElement ty

deriving via Grammor (Ap Typing (Ap [] [JsonProperty])) a
  instance Functor (ObjTypor a)
deriving via Grammor (Ap Typing (Ap [] [JsonProperty])) a
  instance Applicative (ObjTypor a)
deriving via Grammor (Ap Typing (Ap [] [JsonProperty]))
  instance Profunctor ObjTypor
instance Choice ObjTypor where
  left' = coerce
  right' = coerce
instance CocartesianMonoidal ObjTypor
instance CocartesianChoice ObjTypor where
  alternate = either coerce coerce
instance DisjunctiveMonoid (ObjTypor a b) where
  falseP = ObjTypor (pure (Ap []))
  ObjTypor s0 >|< ObjTypor s1 = ObjTypor (liftA2 unite s0 s1)
    where
      unite (Ap shapes0) (Ap shapes1) = Ap (shapes0 <> shapes1)
instance JsonObj JsonTypor ObjTypor where
  jsonDict (JsonTypor k) (JsonTypor t) =
    typedProperty (JsonDict <$> guarded k <*> guarded t)
  k !: JsonTypor t = typedProperty (JsonProperty k False <$> guarded t)
  k ?: JsonTypor t = typedProperty (JsonProperty k True <$> guarded t)

-- | An object type of one property.
typedProperty :: Typing JsonProperty -> ObjTypor a b
typedProperty prop = ObjTypor (Ap ((\p -> Ap [[p]]) <$> prop))

-- | An element of a TypeScript tuple type.
data TupleElement
  = RequiredElement JsonType -- ^ @T@
  | OptionalElement JsonType -- ^ @T?@
  | RestElement JsonType -- ^ @...T[]@
  deriving stock Eq

elementType :: TupleElement -> JsonType
elementType = \case
  RequiredElement t -> t
  OptionalElement t -> t
  RestElement t -> t

-- | TypeScript tuple shapes, widening @(A B)*@ to @[...(A | B)[]]@.
tupleShapes :: JsonElements -> [[TupleElement]]
tupleShapes = \case
  JsonElement t -> [[RequiredElement t]]
  JsonElementsTup els -> map concat (traverse tupleShapes els)
  JsonElementsAlt alts -> concatMap tupleShapes alts
  JsonElements els -> case concatMap (map elementType) (tupleShapes els) of
    [] -> [[]]
    ts -> [[RestElement (jsonUnion ts)]]
  JsonElements1 els ->
    [ shape <> rest
    | shape <- tupleShapes els, rest <- tupleShapes (JsonElements els) ]
  JsonElementsOpt els -> tupleShapes els <> [[]]

-- TypeScript --

{- | TypeScript declarations of the rules of some types, named by their
unqualified names, or else their qualified names, or else their numbered
qualified names, as TypeScript identifiers, in order of their names.
-}
tsDeclarations :: [Bnf JsonType] -> [TsDeclaration]
tsDeclarations bnfs =
  [ TypeAliasDeclaration [ExportKeyword] identifier [] (tsType rules names ruleType)
  | (identifier, ruleType) <- sortOn fst
      [(names Map.! key, ruleType) | (key, ruleType) <- Map.toList rules]
  ]
  where
    rules = Map.fromList (concatMap (Set.toList . rulesBnf) bnfs)
    names = foldl' name Map.empty (Map.keys rules)
    name named key = Map.insert key fresh named
      where
        taken = Map.elems named
        fresh = fromMaybe qualified $ find
          (\candidate -> candidate `notElem` taken
            && candidate `notElem` tsReserved)
          ( tsIdentifier (unqualified key) : qualified
          : [qualified <> "_" <> Text.pack (show n) | n <- [2 :: Int ..]] )
        qualified = tsIdentifier key

-- | Names of types which TypeScript reserves.
tsReserved :: [Text]
tsReserved =
  [ "any", "bigint", "boolean", "false", "never", "null", "number"
  , "object", "string", "symbol", "true", "undefined", "unknown", "void"
  ]

-- | A TypeScript identifier for a rule name, like @Box_List_Int@.
tsIdentifier :: String -> Text
tsIdentifier name = case Text.uncons ident of
  Nothing -> "T"
  Just (c, _) | isDigit c -> "T_" <> ident
  _ -> ident
  where
    ident = Text.intercalate "_"
      [part | part <- Text.split (not . isAlphaNum) (Text.pack spelled)
      , not (Text.null part)]
    spelled = concatMap (\c -> if c == '[' then " List " else [c]) name

{- | The TypeScript type of a JSON type, by its rules & their names,
parenthesized as TypeScript parses it.
-}
tsType :: Map String JsonType -> Map String Text -> JsonType -> TsType
tsType rules names = typeNode
  where
    typeNode = \case
      JsonRule key -> ReferenceType [names Map.! key] []
      JsonNull -> LiteralType NullLiteral
      JsonBoolean -> KeywordType BooleanKeyword
      JsonNumber -> KeywordType NumberKeyword
      JsonString -> KeywordType StringKeyword
      JsonLiteral text -> LiteralType (TextLiteral text)
      JsonSubtype t -> typeNode t
      t@(JsonArray _) -> typeNode (JsonUnion [t])
      JsonObject props -> object props
      JsonUnion ts -> union $ case break isTuple ts of
        (before, _ : _) ->
          map typeNode before
          <> map tuple
            (tsTuples (concat [tupleShapes els | JsonArray els <- ts]))
          <> [typeNode t | t <- drop (length before) ts, not (isTuple t)]
        _ -> map typeNode ts
    isTuple = \case JsonArray _ -> True; _ -> False
    tuple = \case
      [RestElement t] -> ArrayType (operand (typeNode t))
      els -> TupleType $ els <&> \case
        RequiredElement t -> typeNode t
        OptionalElement t -> OptionalType (operand (typeNode t))
        RestElement t -> RestType (ArrayType (operand (typeNode t)))
    -- The intersected parts of an object type: its named properties
    -- & index signature, of its string keys, & a mapped type
    -- of its literal keys, but those which are named, which TypeScript
    -- types apart, like @{ id: T } & { [key in K as …]?: U }@.
    object props = case (named <> indexSignatures, mappedTypes) of
      ([], []) -> ObjectType []
      ([], [objectPart]) -> objectPart
      ([], objectParts) -> IntersectionType objectParts
      (members, objectParts) -> case ObjectType members : objectParts of
        [objectPart] -> objectPart
        allObjectParts -> IntersectionType allObjectParts
      where
        named =
          [ PropertySignature [] (propertyName key) isOptional (Just (typeNode t))
          | JsonProperty key isOptional t <- props ]
        keys = [key | JsonProperty key _ _ <- props]
        dicts =
          [ (keyType, typeAlternatives rules keyType, t)
          | JsonDict keyType t <- props, t /= falseP ]
        indexSignatures =
          [ IndexSignature [] "key" (KeywordType StringKeyword) $ union
              (typeNode t : covered)
          | (_, keyAlternatives, t) <- dicts, JsonString `elem` keyAlternatives ]
        -- An index type also covers the named properties,
        -- as TypeScript requires.
        covered =
          [typeNode t | JsonProperty _ _ t <- props]
          <> [KeywordType UndefinedKeyword | or [o | JsonProperty _ o _ <- props]]
        mappedTypes =
          [ MappedType Nothing "key" base exclusion (Just QuestionToken) (typeNode t)
          | (keyType, keyAlternatives, t) <- dicts
          , let
              literalKeys = [l | JsonLiteral l <- keyAlternatives]
              excluded = [l | l <- literalKeys, l `elem` keys]
              base
                | length literalKeys == length keyAlternatives = typeNode keyType
                | otherwise = union (map (LiteralType . TextLiteral) literalKeys)
              exclusion
                | null excluded = Nothing
                | otherwise = Just $ ConditionalType
                    (ReferenceType ["key"] [])
                    (union (map (LiteralType . TextLiteral) excluded))
                    (KeywordType NeverKeyword)
                    (ReferenceType ["key"] [])
          , length excluded < length literalKeys
          ]
    propertyName key
      | isIdentifier key = PropertyIdentifier key
      | otherwise = PropertyString key
    isIdentifier key = case Text.uncons key of
      Just (c, rest) -> identifierStart c && Text.all identifierChar rest
      Nothing -> False
    identifierStart c = isAlpha c || c == '_' || c == '$'
    identifierChar c = isAlphaNum c || c == '_' || c == '$'

-- | A union of types, flattened, or else its only type, or else @never@.
union :: [TsType] -> TsType
union nodes = case nub (concatMap flatten nodes) of
  [] -> KeywordType NeverKeyword
  [node] -> node
  alts -> UnionType (map member alts)
  where
    flatten = \case
      UnionType alts -> alts
      KeywordType NeverKeyword -> []
      node -> [node]
    member = \case
      node@(ConditionalType {}) -> ParenthesizedType node
      node -> node

-- | A type, parenthesized as an operand of an array or element type.
operand :: TsType -> TsType
operand = \case
  node@(UnionType _) -> ParenthesizedType node
  node@(IntersectionType _) -> ParenthesizedType node
  node@(ConditionalType {}) -> ParenthesizedType node
  node -> node

-- | The alternatives of a type, resolving its rules & widening subtypes.
typeAlternatives :: Map String JsonType -> JsonType -> [JsonType]
typeAlternatives rules = go []
  where
    go seen = \case
      JsonRule key | key `notElem` seen, Just t <- Map.lookup key rules ->
        go (key : seen) t
      JsonUnion ts -> concatMap (go seen) ts
      JsonSubtype t -> go seen t
      t -> [t]

{- | Tuples of some shapes, as TypeScript types them. TypeScript requires
that a tuple type has at most one rest element, no optional element after
a rest element, & no required element after an optional element.
So, the elements from the first rest element to the last are merged
into one rest element, & optional elements are expanded into
alternative shapes wherever they'd be followed by a required or
rest element, or a rest element precedes them.
Then, alternative shapes are merged exactly, where they differ by
one required or optional element's type, into a union, or by one more
element, into an optional or rest element, so that @[A] | [B]@ is @[A | B]@,
@[A] | [A, B]@ is @[A, B?]@ & @[] | [A, ...A[]]@ is @[...A[]]@.
-}
tsTuples :: [[TupleElement]] -> [[TupleElement]]
tsTuples shapes = merged (nub (concatMap (expand False . mergeRests) shapes))
  where
    merged alts =
      case [ (i, j, shape)
           | merge <- [unioned, extended]
           , (i, a) <- zip [0 :: Int ..] alts
           , (j, b) <- zip [0 ..] alts
           , i /= j
           , Just shape <- [merge a b]
           ] of
        (i, j, shape) : _ -> merged
          [ if k == min i j then shape else alt
          | (k, alt) <- zip [0 ..] alts, k /= max i j ]
        [] -> alts
    unioned a b = case break (uncurry (/=)) (zip a b) of
      (same, (x, y) : others)
        | length a == length b, all (uncurry (==)) others
        , Just el <- unionedElement x y ->
            Just (map fst same <> [el] <> map fst others)
      _ -> Nothing
    unionedElement x y = case (x, y) of
      (RequiredElement s, RequiredElement t) -> Just (RequiredElement (s >|< t))
      (OptionalElement s, OptionalElement t) -> Just (OptionalElement (s >|< t))
      _ -> Nothing
    extended a b
      | any isRest a = Nothing
      | otherwise = stripPrefix a b >>= \case
          [RequiredElement t] -> Just (a <> [OptionalElement t])
          [OptionalElement _] -> Just b
          [RestElement _] -> Just b
          [RequiredElement t, RestElement u] | t == u -> Just (a <> [RestElement t])
          _ -> Nothing
    isRest = \case RestElement _ -> True; _ -> False
    mergeRests els = case findIndices isRest els of
      start : rests@(_ : _) ->
        let
          (before, others) = splitAt start els
          (middle, after) = splitAt (last rests - start + 1) others
        in
          before <> [RestElement (jsonUnion (map elementType middle))] <> after
      _ -> els
    expand _ [] = [[]]
    expand restBefore (el : els) = case el of
      OptionalElement t | restBefore || not (optionalTail els) ->
        expand restBefore els <> map (RequiredElement t :) (expand restBefore els)
      RestElement _ -> map (el :) (expand True els)
      _ -> map (el :) (expand restBefore els)
    optionalTail = \case
      [] -> True
      [RestElement _] -> True
      OptionalElement _ : els -> optionalTail els
      _ -> False

-- Json instance helpers

-- | An enumeration of a bounded `Enum`, by the names of its values.
jsonEnumerated :: (Bounded a, Enum a, JsonStr p) => (a -> Text) -> p a a
jsonEnumerated name = jsonEnumWith
  (\a -> fromEnum a - fromEnum (minBound `asTypeOf` a))
  [(name a, a) | a <- [minBound .. maxBound]]

boundedScientific :: Scientific -> Maybe Scientific
boundedScientific s = s <$ guard (abs (base10Exponent s) <= 1024)

_BoundedInteger :: (Integral a, Bounded a) => Prism' Scientific a
_BoundedInteger = prism' fromIntegral toBoundedInteger

jsonBoundedInteger :: (Integral a, Bounded a, JsonVal p) => p a a
jsonBoundedInteger = _BoundedInteger ?< jsonNumber

_Integer :: Prism' Scientific Integer
_Integer = prism' fromInteger $
  boundedScientific >=> either (const Nothing) Just . floatingOrInteger @Double

_Natural :: Prism' Scientific Natural
_Natural = prism' fromIntegral $ \s -> do
  i <- preview _Integer s
  fromInteger i <$ guard (i >= 0)

jsonRealFloat :: (RealFloat a, JsonVal p) => p a a -> p a a
jsonRealFloat finite = dimap finiteness (either id id) (finite >+< nonFinite)
  where
    finiteness x = if isNaN x || isInfinite x then Right x else Left x
    nonFinite = dimap sign value (jsonNull >+< "+inf" >+< "-inf")
    sign x
      | isNaN x = Left ()
      | x > 0 = Right (Left ())
      | otherwise = Right (Right ())
    value = either (\_ -> 0/0) (either (\_ -> 1/0) (\_ -> negate 1/0))
{-# INLINE jsonRealFloat #-}

jsonRealFrac :: (Fractional a, Real a, JsonVal p) => p a a
jsonRealFrac =
  prism' realToFrac (fmap realToFrac . boundedScientific) ?< jsonNumber


jsonKeyText :: JsonStr p => p Key Key
jsonKeyText = iso Key.toText Key.fromText >~ jsonText

-- | Read a `Scientific`, quickly when it's a canonical integer.
readScientific :: Text -> Maybe Scientific
readScientific t
  | canonical, Right (i, _) <- TextRead.signed TextRead.decimal t =
      Just (fromInteger i)
  | otherwise =
      listToMaybe [s | (s, "") <- readP_to_S scientificP (Text.unpack t)]
  where
    digits = fromMaybe t (Text.stripPrefix "-" t)
    canonical = not (Text.null digits) && Text.all isDigit digits
      && (Text.length digits == 1 || Text.take 1 digits /= "0")

-- | `Scientific` map keys, as @aeson@ renders them.
jsonScientificKey :: JsonStr p => p Scientific Scientific
jsonScientificKey = prism' render readScientific ?< jsonText
  where
    render s
      | e < 0 || e > 1024 = Text.pack (formatScientific Generic Nothing s)
      | otherwise = Text.pack (show (coefficient s * 10 ^ e))
      where
        e = base10Exponent s

-- | Integral map keys, as @aeson@ renders them.
jsonIntKey :: (Show a, JsonStr p) => APrism' Scientific a -> p a a
jsonIntKey integral = jsonEncodedText $ prism shown $ \t ->
  maybe (Left (t, Encoding.text t)) Right
    (readScientific t >>= preview (clonePrism integral))
  where
    shown a = (Text.pack (show a), Encoding.unsafeToEncoding
      (Builder.char7 '"' <> Builder.string7 (show a) <> Builder.char7 '"'))

-- | `RealFloat` map keys, as @aeson@ renders them.
jsonRealFloatKey :: (RealFloat a, Show a, JsonStr p) => p a a
jsonRealFloatKey = prism' render parse ?< jsonText
  where
    render d
      | isInfinite d = if d > 0 then "+inf" else "-inf"
      | otherwise = Text.pack (show d)
    parse = \case
      "NaN" -> Just (0/0)
      "+inf" -> Just (1/0)
      "-inf" -> Just (negate 1/0)
      t -> toRealFloat <$> readScientific t

-- | Transform a key, if there's one.
overKey
  :: (forall k. JsonStr k => k a a -> k b b)
  -> Maybe (forall k. JsonStr k => k a a)
  -> Maybe (forall k. JsonStr k => k b b)
overKey f = \case
  Just key -> Just (f key)
  Nothing -> Nothing

-- Json instances

-- base
instance Json Bool where
  json = jsonBool
  {-# INLINE json #-}
  jsonKey = Just (jsonEnumerated (\b -> if b then "true" else "false"))
instance Json Ordering where
  json = jsonTyped (jsonEnumerated (Text.pack . show))
instance Json () where
  json = jsonTuple oneP
  jsonOmitField = Just (only ())
instance Json Void where
  json = zeroP
  jsonKey = Just (prism' absurd (const Nothing) ?< jsonText)

jsonChar :: JsonStr p => p Char Char
jsonChar = prism' Text.singleton single ?< jsonText
  where
    single t = case Text.uncons t of
      Just (c, rest) | Text.null rest -> Just c
      _ -> Nothing

instance Json Char where
  json = jsonTyped jsonChar
  jsonList = jsonString
  jsonKey = Just jsonChar
  jsonKeyList = Just jsonString
instance Json a => Json [a] where
  json = jsonList
  {-# INLINE json #-}
  jsonKey = jsonKeyList @a
instance Json a => Json (Maybe a) where
  json = jsonNullable json
  {-# INLINE json #-}
  jsonOmitField = Just _Nothing
instance (Json a, Json b) => Json (Either a b) where
  json = jsonTag "Left" json >+< jsonTag "Right" json
  {-# INLINE json #-}
instance Json Double where
  json = jsonTyped (jsonRealFloat jsonDouble)
  {-# INLINE json #-}
  jsonKey = Just jsonRealFloatKey
instance Json Float where
  json = jsonTyped $
    jsonRealFloat (iso fromFloatDigits toRealFloat >~ jsonNumber)
  {-# INLINE json #-}
  jsonKey = Just jsonRealFloatKey
instance (Integral a, Json a) => Json (Ratio a) where
  json = prism'
    (\r -> (numerator r, denominator r))
    (\(n, d) -> n % d <$ guard (d /= 0))
    ?< jsonObject ("numerator" !: json >*< "denominator" !: json)
instance HasResolution a => Json (Fixed a) where
  json = jsonRealFrac
  jsonKey = Just (iso realToFrac realToFrac >~ jsonScientificKey)
instance Json Int where
  json = jsonTyped jsonInt
  {-# INLINE json #-}
  jsonKey = Just (jsonIntKey _BoundedInteger)
instance Json Int8 where
  json = jsonTyped jsonInt8
  {-# INLINE json #-}
  jsonKey = Just (jsonIntKey _BoundedInteger)
instance Json Int16 where
  json = jsonTyped jsonInt16
  {-# INLINE json #-}
  jsonKey = Just (jsonIntKey _BoundedInteger)
instance Json Int32 where
  json = jsonTyped jsonInt32
  {-# INLINE json #-}
  jsonKey = Just (jsonIntKey _BoundedInteger)
instance Json Int64 where
  json = jsonTyped jsonInt64
  {-# INLINE json #-}
  jsonKey = Just (jsonIntKey _BoundedInteger)
instance Json Word where
  json = jsonTyped jsonWord
  {-# INLINE json #-}
  jsonKey = Just (jsonIntKey _BoundedInteger)
instance Json Word8 where
  json = jsonTyped jsonWord8
  {-# INLINE json #-}
  jsonKey = Just (jsonIntKey _BoundedInteger)
instance Json Word16 where
  json = jsonTyped jsonWord16
  {-# INLINE json #-}
  jsonKey = Just (jsonIntKey _BoundedInteger)
instance Json Word32 where
  json = jsonTyped jsonWord32
  {-# INLINE json #-}
  jsonKey = Just (jsonIntKey _BoundedInteger)
instance Json Word64 where
  json = jsonTyped jsonWord64
  {-# INLINE json #-}
  jsonKey = Just (jsonIntKey _BoundedInteger)
instance Json Integer where
  json = jsonTyped jsonInteger
  {-# INLINE json #-}
  jsonKey = Just (jsonIntKey _Integer)
instance Json Natural where
  json = jsonTyped jsonNatural
  {-# INLINE json #-}
  jsonKey = Just (jsonIntKey _Natural)
instance Json CTime where json = coerced >~ json @Int64

jsonVersion :: JsonStr p => p Version Version
jsonVersion = prism' (Text.pack . showVersion) version ?< jsonText
  where
    version t =
      listToMaybe [v | (v, "") <- readP_to_S parseVersion (Text.unpack t)]

instance Json Version where
  json = jsonTyped jsonVersion
  jsonKey = Just jsonVersion
instance Json a => Json (NonEmpty a) where
  json = prism' toList nonEmpty ?< jsonTuple (someP (jsonElem json))
instance Json a => Json (Solo a) where
  json = iso getSolo MkSolo >~ json @a
  jsonList = iso (map getSolo) (map MkSolo) >~ jsonList @a
  jsonKey = overKey (iso getSolo MkSolo >~) (jsonKey @a)
  jsonKeyList = overKey (iso (map getSolo) (map MkSolo) >~) (jsonKeyList @a)
instance Json a => Json (Identity a) where
  json = coerced >~ json @a
  jsonOmitField = (coerced .) <$> jsonOmitField @a
  jsonList = coerced >~ jsonList @a
  jsonKey = overKey (coerced >~) (jsonKey @a)
  jsonKeyList = overKey (coerced >~) (jsonKeyList @a)
instance Json a => Json (Const a b) where
  json = coerced >~ json @a
  jsonOmitField = (coerced .) <$> jsonOmitField @a
  jsonKey = overKey (coerced >~) (jsonKey @a)
instance Json (f (g a)) => Json (Compose f g a) where
  json = coerced >~ json @(f (g a))
instance (Json (f a), Json (g a)) => Json (Functor.Product f g a) where
  json = gtuple
instance (Json (f a), Json (g a)) => Json (Functor.Sum f g a) where
  json = iso
    (\case Functor.InL x -> Left x; Functor.InR y -> Right y)
    (either Functor.InL Functor.InR)
    >~ jsonTag "InL" json >+< jsonTag "InR" json
instance Json a => Json (Down a) where
  json = coerced >~ json @a
  jsonList = coerced >~ jsonList @a
instance Json a => Json (Monoid.Dual a) where
  json = coerced >~ json @a
  jsonList = coerced >~ jsonList @a
instance Json a => Json (Monoid.First a) where json = coerced >~ json @(Maybe a)
instance Json a => Json (Monoid.Last a) where json = coerced >~ json @(Maybe a)
instance Json a => Json (Semigroup.Min a) where
  json = coerced >~ json @a
  jsonList = coerced >~ jsonList @a
instance Json a => Json (Semigroup.Max a) where
  json = coerced >~ json @a
  jsonList = coerced >~ jsonList @a
instance Json a => Json (Semigroup.First a) where
  json = coerced >~ json @a
  jsonList = coerced >~ jsonList @a
instance Json a => Json (Semigroup.Last a) where
  json = coerced >~ json @a
  jsonList = coerced >~ jsonList @a
instance Json a => Json (Semigroup.WrappedMonoid a) where
  json = coerced >~ json @a
  jsonList = coerced >~ jsonList @a
instance Json a => Json (Semigroup.Sum a) where
  json = coerced >~ json @a
  jsonList = coerced >~ jsonList @a
instance Json a => Json (Semigroup.Product a) where
  json = coerced >~ json @a
  jsonList = coerced >~ jsonList @a
instance Json Semigroup.All where json = coerced >~ json @Bool
instance Json Semigroup.Any where json = coerced >~ json @Bool
instance Json (Proxy a) where
  json = dimap (const ()) (const Proxy) jsonNull
  jsonOmitField = Just (only Proxy)
-- tuples
-- | An element of a tuple, by its projection.
projectElem :: (Json a, JsonVal p, JsonTup p q) => (s -> a) -> q s a
projectElem f = lmap f (jsonElem json)
{-# INLINE projectElem #-}

instance (Json a, Json b) => Json (a, b) where
  json = jsonPair json json
  {-# INLINE json #-}
  jsonList = jsonArray json
  {-# INLINE jsonList #-}
instance (Json a, Json b, Json c) => Json (a, b, c) where
  json = jsonTuple $ (,,)
    <$> projectElem (\(a, _, _) -> a)
    <*> projectElem (\(_, b, _) -> b)
    <*> projectElem (\(_, _, c) -> c)
  {-# INLINE json #-}
  jsonList = jsonArray json
  {-# INLINE jsonList #-}
instance (Json a, Json b, Json c, Json d) => Json (a, b, c, d) where
  json = jsonTuple $ (,,,)
    <$> projectElem (\(a, _, _, _) -> a)
    <*> projectElem (\(_, b, _, _) -> b)
    <*> projectElem (\(_, _, c, _) -> c)
    <*> projectElem (\(_, _, _, d) -> d)
instance (Json a, Json b, Json c, Json d, Json e) => Json (a, b, c, d, e) where
  json = jsonTuple $ (,,,,)
    <$> projectElem (\(a, _, _, _, _) -> a)
    <*> projectElem (\(_, b, _, _, _) -> b)
    <*> projectElem (\(_, _, c, _, _) -> c)
    <*> projectElem (\(_, _, _, d, _) -> d)
    <*> projectElem (\(_, _, _, _, e) -> e)
instance
  ( Json a, Json b, Json c, Json d, Json e, Json f )
  => Json (a, b, c, d, e, f) where
  json = jsonTuple $ (,,,,,)
    <$> projectElem (\(a, _, _, _, _, _) -> a)
    <*> projectElem (\(_, b, _, _, _, _) -> b)
    <*> projectElem (\(_, _, c, _, _, _) -> c)
    <*> projectElem (\(_, _, _, d, _, _) -> d)
    <*> projectElem (\(_, _, _, _, e, _) -> e)
    <*> projectElem (\(_, _, _, _, _, f) -> f)
instance
  ( Json a, Json b, Json c, Json d, Json e, Json f, Json g )
  => Json (a, b, c, d, e, f, g) where
  json = jsonTuple $ (,,,,,,)
    <$> projectElem (\(a, _, _, _, _, _, _) -> a)
    <*> projectElem (\(_, b, _, _, _, _, _) -> b)
    <*> projectElem (\(_, _, c, _, _, _, _) -> c)
    <*> projectElem (\(_, _, _, d, _, _, _) -> d)
    <*> projectElem (\(_, _, _, _, e, _, _) -> e)
    <*> projectElem (\(_, _, _, _, _, f, _) -> f)
    <*> projectElem (\(_, _, _, _, _, _, g) -> g)
instance
  ( Json a, Json b, Json c, Json d, Json e, Json f, Json g, Json h )
  => Json (a, b, c, d, e, f, g, h) where
  json = jsonTuple $ (,,,,,,,)
    <$> projectElem (\(a, _, _, _, _, _, _, _) -> a)
    <*> projectElem (\(_, b, _, _, _, _, _, _) -> b)
    <*> projectElem (\(_, _, c, _, _, _, _, _) -> c)
    <*> projectElem (\(_, _, _, d, _, _, _, _) -> d)
    <*> projectElem (\(_, _, _, _, e, _, _, _) -> e)
    <*> projectElem (\(_, _, _, _, _, f, _, _) -> f)
    <*> projectElem (\(_, _, _, _, _, _, g, _) -> g)
    <*> projectElem (\(_, _, _, _, _, _, _, h) -> h)
instance
  ( Json a, Json b, Json c, Json d, Json e, Json f, Json g, Json h, Json i )
  => Json (a, b, c, d, e, f, g, h, i) where
  json = jsonTuple $ (,,,,,,,,)
    <$> projectElem (\(a, _, _, _, _, _, _, _, _) -> a)
    <*> projectElem (\(_, b, _, _, _, _, _, _, _) -> b)
    <*> projectElem (\(_, _, c, _, _, _, _, _, _) -> c)
    <*> projectElem (\(_, _, _, d, _, _, _, _, _) -> d)
    <*> projectElem (\(_, _, _, _, e, _, _, _, _) -> e)
    <*> projectElem (\(_, _, _, _, _, f, _, _, _) -> f)
    <*> projectElem (\(_, _, _, _, _, _, g, _, _) -> g)
    <*> projectElem (\(_, _, _, _, _, _, _, h, _) -> h)
    <*> projectElem (\(_, _, _, _, _, _, _, _, i) -> i)
instance
  ( Json a, Json b, Json c, Json d, Json e, Json f, Json g, Json h, Json i
  , Json j )
  => Json (a, b, c, d, e, f, g, h, i, j) where
  json = jsonTuple $ (,,,,,,,,,)
    <$> projectElem (\(a, _, _, _, _, _, _, _, _, _) -> a)
    <*> projectElem (\(_, b, _, _, _, _, _, _, _, _) -> b)
    <*> projectElem (\(_, _, c, _, _, _, _, _, _, _) -> c)
    <*> projectElem (\(_, _, _, d, _, _, _, _, _, _) -> d)
    <*> projectElem (\(_, _, _, _, e, _, _, _, _, _) -> e)
    <*> projectElem (\(_, _, _, _, _, f, _, _, _, _) -> f)
    <*> projectElem (\(_, _, _, _, _, _, g, _, _, _) -> g)
    <*> projectElem (\(_, _, _, _, _, _, _, h, _, _) -> h)
    <*> projectElem (\(_, _, _, _, _, _, _, _, i, _) -> i)
    <*> projectElem (\(_, _, _, _, _, _, _, _, _, j) -> j)
instance
  ( Json a, Json b, Json c, Json d, Json e, Json f, Json g, Json h, Json i
  , Json j, Json k )
  => Json (a, b, c, d, e, f, g, h, i, j, k) where
  json = jsonTuple $ (,,,,,,,,,,)
    <$> projectElem (\(a, _, _, _, _, _, _, _, _, _, _) -> a)
    <*> projectElem (\(_, b, _, _, _, _, _, _, _, _, _) -> b)
    <*> projectElem (\(_, _, c, _, _, _, _, _, _, _, _) -> c)
    <*> projectElem (\(_, _, _, d, _, _, _, _, _, _, _) -> d)
    <*> projectElem (\(_, _, _, _, e, _, _, _, _, _, _) -> e)
    <*> projectElem (\(_, _, _, _, _, f, _, _, _, _, _) -> f)
    <*> projectElem (\(_, _, _, _, _, _, g, _, _, _, _) -> g)
    <*> projectElem (\(_, _, _, _, _, _, _, h, _, _, _) -> h)
    <*> projectElem (\(_, _, _, _, _, _, _, _, i, _, _) -> i)
    <*> projectElem (\(_, _, _, _, _, _, _, _, _, j, _) -> j)
    <*> projectElem (\(_, _, _, _, _, _, _, _, _, _, k) -> k)
instance
  ( Json a, Json b, Json c, Json d, Json e, Json f, Json g, Json h, Json i
  , Json j, Json k, Json l )
  => Json (a, b, c, d, e, f, g, h, i, j, k, l) where
  json = jsonTuple $ (,,,,,,,,,,,)
    <$> projectElem (\(a, _, _, _, _, _, _, _, _, _, _, _) -> a)
    <*> projectElem (\(_, b, _, _, _, _, _, _, _, _, _, _) -> b)
    <*> projectElem (\(_, _, c, _, _, _, _, _, _, _, _, _) -> c)
    <*> projectElem (\(_, _, _, d, _, _, _, _, _, _, _, _) -> d)
    <*> projectElem (\(_, _, _, _, e, _, _, _, _, _, _, _) -> e)
    <*> projectElem (\(_, _, _, _, _, f, _, _, _, _, _, _) -> f)
    <*> projectElem (\(_, _, _, _, _, _, g, _, _, _, _, _) -> g)
    <*> projectElem (\(_, _, _, _, _, _, _, h, _, _, _, _) -> h)
    <*> projectElem (\(_, _, _, _, _, _, _, _, i, _, _, _) -> i)
    <*> projectElem (\(_, _, _, _, _, _, _, _, _, j, _, _) -> j)
    <*> projectElem (\(_, _, _, _, _, _, _, _, _, _, k, _) -> k)
    <*> projectElem (\(_, _, _, _, _, _, _, _, _, _, _, l) -> l)
instance
  ( Json a, Json b, Json c, Json d, Json e, Json f, Json g, Json h, Json i
  , Json j, Json k, Json l, Json m )
  => Json (a, b, c, d, e, f, g, h, i, j, k, l, m) where
  json = jsonTuple $ (,,,,,,,,,,,,)
    <$> projectElem (\(a, _, _, _, _, _, _, _, _, _, _, _, _) -> a)
    <*> projectElem (\(_, b, _, _, _, _, _, _, _, _, _, _, _) -> b)
    <*> projectElem (\(_, _, c, _, _, _, _, _, _, _, _, _, _) -> c)
    <*> projectElem (\(_, _, _, d, _, _, _, _, _, _, _, _, _) -> d)
    <*> projectElem (\(_, _, _, _, e, _, _, _, _, _, _, _, _) -> e)
    <*> projectElem (\(_, _, _, _, _, f, _, _, _, _, _, _, _) -> f)
    <*> projectElem (\(_, _, _, _, _, _, g, _, _, _, _, _, _) -> g)
    <*> projectElem (\(_, _, _, _, _, _, _, h, _, _, _, _, _) -> h)
    <*> projectElem (\(_, _, _, _, _, _, _, _, i, _, _, _, _) -> i)
    <*> projectElem (\(_, _, _, _, _, _, _, _, _, j, _, _, _) -> j)
    <*> projectElem (\(_, _, _, _, _, _, _, _, _, _, k, _, _) -> k)
    <*> projectElem (\(_, _, _, _, _, _, _, _, _, _, _, l, _) -> l)
    <*> projectElem (\(_, _, _, _, _, _, _, _, _, _, _, _, m) -> m)
instance
  ( Json a, Json b, Json c, Json d, Json e, Json f, Json g, Json h, Json i
  , Json j, Json k, Json l, Json m, Json n )
  => Json (a, b, c, d, e, f, g, h, i, j, k, l, m, n) where
  json = jsonTuple $ (,,,,,,,,,,,,,)
    <$> projectElem (\(a, _, _, _, _, _, _, _, _, _, _, _, _, _) -> a)
    <*> projectElem (\(_, b, _, _, _, _, _, _, _, _, _, _, _, _) -> b)
    <*> projectElem (\(_, _, c, _, _, _, _, _, _, _, _, _, _, _) -> c)
    <*> projectElem (\(_, _, _, d, _, _, _, _, _, _, _, _, _, _) -> d)
    <*> projectElem (\(_, _, _, _, e, _, _, _, _, _, _, _, _, _) -> e)
    <*> projectElem (\(_, _, _, _, _, f, _, _, _, _, _, _, _, _) -> f)
    <*> projectElem (\(_, _, _, _, _, _, g, _, _, _, _, _, _, _) -> g)
    <*> projectElem (\(_, _, _, _, _, _, _, h, _, _, _, _, _, _) -> h)
    <*> projectElem (\(_, _, _, _, _, _, _, _, i, _, _, _, _, _) -> i)
    <*> projectElem (\(_, _, _, _, _, _, _, _, _, j, _, _, _, _) -> j)
    <*> projectElem (\(_, _, _, _, _, _, _, _, _, _, k, _, _, _) -> k)
    <*> projectElem (\(_, _, _, _, _, _, _, _, _, _, _, l, _, _) -> l)
    <*> projectElem (\(_, _, _, _, _, _, _, _, _, _, _, _, m, _) -> m)
    <*> projectElem (\(_, _, _, _, _, _, _, _, _, _, _, _, _, n) -> n)
instance
  ( Json a, Json b, Json c, Json d, Json e, Json f, Json g, Json h, Json i
  , Json j, Json k, Json l, Json m, Json n, Json o )
  => Json (a, b, c, d, e, f, g, h, i, j, k, l, m, n, o) where
  json = jsonTuple $ (,,,,,,,,,,,,,,)
    <$> projectElem (\(a, _, _, _, _, _, _, _, _, _, _, _, _, _, _) -> a)
    <*> projectElem (\(_, b, _, _, _, _, _, _, _, _, _, _, _, _, _) -> b)
    <*> projectElem (\(_, _, c, _, _, _, _, _, _, _, _, _, _, _, _) -> c)
    <*> projectElem (\(_, _, _, d, _, _, _, _, _, _, _, _, _, _, _) -> d)
    <*> projectElem (\(_, _, _, _, e, _, _, _, _, _, _, _, _, _, _) -> e)
    <*> projectElem (\(_, _, _, _, _, f, _, _, _, _, _, _, _, _, _) -> f)
    <*> projectElem (\(_, _, _, _, _, _, g, _, _, _, _, _, _, _, _) -> g)
    <*> projectElem (\(_, _, _, _, _, _, _, h, _, _, _, _, _, _, _) -> h)
    <*> projectElem (\(_, _, _, _, _, _, _, _, i, _, _, _, _, _, _) -> i)
    <*> projectElem (\(_, _, _, _, _, _, _, _, _, j, _, _, _, _, _) -> j)
    <*> projectElem (\(_, _, _, _, _, _, _, _, _, _, k, _, _, _, _) -> k)
    <*> projectElem (\(_, _, _, _, _, _, _, _, _, _, _, l, _, _, _) -> l)
    <*> projectElem (\(_, _, _, _, _, _, _, _, _, _, _, _, m, _, _) -> m)
    <*> projectElem (\(_, _, _, _, _, _, _, _, _, _, _, _, _, n, _) -> n)
    <*> projectElem (\(_, _, _, _, _, _, _, _, _, _, _, _, _, _, o) -> o)

-- text
instance Json Text where
  json = jsonText
  {-# INLINE json #-}
  jsonKey = Just jsonText
instance Json LText.Text where
  json = iso LText.toStrict LText.fromStrict >~ jsonText
  jsonKey = Just (iso LText.toStrict LText.fromStrict >~ jsonText)
instance Json ShortText where
  json = iso ShortText.toText ShortText.fromText >~ jsonText
  jsonKey = Just (iso ShortText.toText ShortText.fromText >~ jsonText)

-- scientific
instance Json Scientific where
  json = jsonNumber
  jsonKey = Just jsonScientificKey

-- containers
instance Json a => Json (Seq a) where
  json = iso toList Seq.fromList >~ jsonArray json
instance (Ord a, Json a) => Json (Set a) where
  json = iso Set.toList Set.fromList >~ jsonArray json
instance Json IntSet where
  json = iso IntSet.toList IntSet.fromList >~ json @[Int]
instance Json a => Json (IntMap a) where
  json = iso IntMap.toList IntMap.fromList >~ json @[(Int, a)]
instance (Ord k, Json k, Json v) => Json (Map k v) where
  json = case jsonKey @k of
    Just key -> jsonMap key json
    Nothing -> iso Map.toList Map.fromList >~ json
instance (Typeable a, Json a) => Json (Tree a) where
  json = jsonTyped gtuple

-- dlist
instance Json a => Json (DList a) where
  json = iso DList.toList DList.fromList >~ jsonArray json
instance Json a => Json (DNonEmpty a) where
  json = iso DNonEmpty.toNonEmpty DNonEmpty.fromNonEmpty >~ json @(NonEmpty a)

-- vector
instance Json a => Json (Vector a) where
  json = iso Vector.toList Vector.fromList >~ jsonArray json
instance (Storable a, Json a) => Json (VS.Vector a) where
  json = iso VG.toList VG.fromList >~ jsonArray json
instance (VP.Prim a, Json a) => Json (VP.Vector a) where
  json = iso VG.toList VG.fromList >~ jsonArray json
instance (VU.Unbox a, Json a) => Json (VU.Vector a) where
  json = iso VG.toList VG.fromList >~ jsonArray json

-- primitive
instance Json a => Json (Array a) where
  json = iso Exts.toList Exts.fromList >~ json @[a]
instance Json a => Json (SmallArray a) where
  json = iso Exts.toList Exts.fromList >~ json @[a]
instance (Prim a, Json a) => Json (PrimArray a) where
  json = iso Exts.toList Exts.fromList >~ json @[a]

-- unordered-containers
instance (Eq a, Hashable a, Json a) => Json (HashSet a) where
  json = iso HashSet.toList HashSet.fromList >~ jsonArray json
instance (Eq k, Hashable k, Json k, Json v) => Json (HashMap k v) where
  json = case jsonKey @k of
    Just key -> jsonHashMap key json
    Nothing -> iso HashMap.toList HashMap.fromList >~ json

-- aeson
instance Json Key where
  json = jsonKeyText
  jsonKey = Just jsonKeyText
instance Json v => Json (KeyMap v) where
  json = iso KeyMap.toList KeyMap.fromList
    >~ jsonObject (jsonDict jsonKeyText json)
instance Json Value where
  json = jsonValue
instance Json DotNetTime where
  json = jsonTyped (prism' render parse ?< jsonText)
    where
      render (DotNetTime t) = Text.pack
        ( formatTime defaultTimeLocale "/Date(%s" t
        <> take 3 (formatTime defaultTimeLocale "%q" t)
        <> ")/" )
      parse t =
        let (s, m) = Text.splitAt (Text.length t - 5) t
        in DotNetTime <$> parseTimeM True defaultTimeLocale
          "/Date(%s%Q)/" (Text.unpack (Text.concat [s, ".", m]))

-- time

-- | A time, encoded as @aeson@ encodes it.
encodedTime
  :: (a -> Encoding.Encoding' Text) -> (Text -> Either String a)
  -> Prism Text (Text, Encoding.Encoding' Text) a a
encodedTime f g = prism
  (\a -> let encoded = f a in (encodedText encoded, encoded))
  (\t -> either (\_ -> Left (t, Encoding.text t)) Right (g t))
  where
    encodedText = Text.dropAround (== '"') . Text.decodeLatin1
      . LByteString.toStrict . Encoding.encodingToLazyByteString

_Day :: Prism Text (Text, Encoding.Encoding' Text) Day Day
_Day = encodedTime Encoding.day TimeText.parseDay
instance Json Day where
  json = jsonTyped (jsonEncodedText _Day)
  jsonKey = Just (jsonEncodedText _Day)

_Month :: Prism Text (Text, Encoding.Encoding' Text) Month Month
_Month = encodedTime Encoding.month TimeText.parseMonth
instance Json Month where
  json = jsonTyped (jsonEncodedText _Month)
  jsonKey = Just (jsonEncodedText _Month)

_Quarter :: Prism Text (Text, Encoding.Encoding' Text) Quarter Quarter
_Quarter = encodedTime Encoding.quarter TimeText.parseQuarter
instance Json Quarter where
  json = jsonTyped (jsonEncodedText _Quarter)
  jsonKey = Just (jsonEncodedText _Quarter)

_TimeOfDay :: Prism Text (Text, Encoding.Encoding' Text) TimeOfDay TimeOfDay
_TimeOfDay = encodedTime Encoding.timeOfDay TimeText.parseTimeOfDay
instance Json TimeOfDay where
  json = jsonTyped (jsonEncodedText _TimeOfDay)
  jsonKey = Just (jsonEncodedText _TimeOfDay)

_LocalTime :: Prism Text (Text, Encoding.Encoding' Text) LocalTime LocalTime
_LocalTime = encodedTime Encoding.localTime TimeText.parseLocalTime
instance Json LocalTime where
  json = jsonTyped (jsonEncodedText _LocalTime)
  jsonKey = Just (jsonEncodedText _LocalTime)

_ZonedTime :: Prism Text (Text, Encoding.Encoding' Text) ZonedTime ZonedTime
_ZonedTime = encodedTime Encoding.zonedTime TimeText.parseZonedTime
instance Json ZonedTime where
  json = jsonTyped (jsonEncodedText _ZonedTime)
  jsonKey = Just (jsonEncodedText _ZonedTime)

_UTCTime :: Prism Text (Text, Encoding.Encoding' Text) UTCTime UTCTime
_UTCTime = encodedTime Encoding.utcTime TimeText.parseUTCTime
instance Json UTCTime where
  json = jsonTyped (jsonEncodedText _UTCTime)
  jsonKey = Just (jsonEncodedText _UTCTime)
instance Json NominalDiffTime where json = jsonTyped jsonRealFrac
instance Json DiffTime where json = jsonTyped jsonRealFrac
instance Json SystemTime where
  json = jsonTyped (prism' render parse ?< jsonNumber)
    where
      render (MkSystemTime s ns) =
        realToFrac (fromIntegral s + fromIntegral ns / 1000000000 :: Nano)
      parse sci = do
        n <- realToFrac <$> boundedScientific sci :: Maybe Nano
        let
          r = resolution n
          (s, ns) = floor (n * fromInteger r) `divMod` r
        Just (MkSystemTime (fromInteger s) (fromInteger ns))
instance Json CalendarDiffTime where
  json = dimap (\(CalendarDiffTime m t) -> (m, t)) (uncurry CalendarDiffTime)
    (jsonObject ("months" !: json >*< "time" !: json))
instance Json CalendarDiffDays where
  json = dimap (\(CalendarDiffDays m d) -> (m, d)) (uncurry CalendarDiffDays)
    (jsonObject ("months" !: json >*< "days" !: json))

-- | Days of the week, named as @aeson@ names them.
weekdays :: JsonStr p => p DayOfWeek DayOfWeek
weekdays = jsonEnumWith (\day -> fromEnum day - 1)
  [ (Text.toLower (Text.pack (show day)), day)
  | day <- [Monday, Tuesday, Wednesday, Thursday, Friday, Saturday, Sunday]
  ]

instance Json DayOfWeek where
  json = jsonTyped weekdays
  jsonKey = Just (jsonTyped weekdays)

-- | Quarters of the year, named as @aeson@ names them.
quarters :: JsonStr p => p QuarterOfYear QuarterOfYear
quarters = jsonEnumerated (Text.toLower . Text.pack . show)

instance Json QuarterOfYear where
  json = jsonTyped quarters
  jsonKey = Just (jsonTyped quarters)

-- uuid-types

jsonUUID :: JsonStr p => p UUID UUID
jsonUUID = prism' UUID.toText UUID.fromText ?< jsonText

instance Json UUID where
  json = jsonTyped jsonUUID
  jsonKey = Just jsonUUID

-- network-uri

jsonURI :: JsonStr p => p URI URI
jsonURI = prism'
  (\uri -> Text.pack (URI.uriToString id uri ""))
  (URI.parseURI . Text.unpack)
  ?< jsonText

instance Json URI where
  json = jsonTyped jsonURI
  jsonKey = Just jsonURI

-- data-fix
instance (Typeable f, Json (f (Fix f))) => Json (Fix f) where
  json = jsonTyped (iso unFix Fix >~ json)
instance (Functor f, Typeable f, Json (f (Fix f))) => Json (Mu f) where
  json = iso (foldMu Fix) (unfoldMu unFix) >~ json @(Fix f)
instance (Functor f, Typeable f, Json (f (Fix f))) => Json (Nu f) where
  json = iso (foldNu Fix) (unfoldNu unFix) >~ json @(Fix f)

-- jsonTag
instance Json b => Json (Tagged a b) where
  json = coerced >~ json @b
  jsonOmitField = (coerced .) <$> jsonOmitField @b
  jsonKey = overKey (coerced >~) (jsonKey @b)
  jsonKeyList = overKey (coerced >~) (jsonKeyList @b)

-- these
instance (Json a, Json b) => Json (These a b) where
  json = orP
    [ _These >? jsonObjectStrict ("This" !: json >*< "That" !: json)
    , _This >? jsonTag "This" json
    , _That >? jsonTag "That" json
    ]
instance (Json (f a), Json (g a)) => Json (These1 f g a) where
  json = iso fromThese1 toThese1 >~ json @(These (f a) (g a))
    where
      fromThese1 = \case
        This1 a -> This a
        That1 b -> That b
        These1 a b -> These a b
      toThese1 = \case
        This a -> This1 a
        That b -> That1 b
        These a b -> These1 a b

-- strict
instance Json a => Json (Strict.Maybe a) where
  json = iso Strict.toLazy Strict.toStrict >~ json @(Maybe a)
  jsonOmitField = Just (nearly Strict.Nothing Strict.isNothing)
instance (Json a, Json b) => Json (Strict.Either a b) where
  json = iso Strict.toLazy Strict.toStrict >~ json @(Either a b)
instance (Json a, Json b) => Json (Strict.These a b) where
  json = iso Strict.toLazy Strict.toStrict >~ json @(These a b)
instance (Json a, Json b) => Json (Strict.Pair a b) where
  json = iso Strict.toLazy Strict.toStrict >~ json @(a, b)

-- Generics

-- | The `GHC.Generic` `Json` grammar, by @aeson@'s default options.
instance
  ( GHC.Generic a, GHC.Rep a ~ GHC.D1 d f, GSum f, Typeable a
  , EnumTag (AllNullary f) a
  ) => Json (GHC.Generically a) where
    json = dimap (\(GHC.Generically a) -> a) GHC.Generically
      (jsonGeneric Aeson.defaultOptions)
    {-# INLINABLE json #-}

{- | The `GHC.Generic` `Json` grammar by @aeson@'s `Aeson.Options`,
compatible with @aeson@'s generic instances by the same options,
defined as a `rule` named by its `Typeable` type, so that each
instantiation of a parametric type is its own (possibly recursive)
definition.

For hot instances used across modules, add an @INLINABLE@ pragma on `json`
so GHC can specialize the generic representation to each interpreter
(such as `jsonEncode`).
-}
jsonGeneric
  :: forall a d f p
   . ( GHC.Generic a, GHC.Rep a ~ GHC.D1 d f, GSum f, Typeable a
     , EnumTag (AllNullary f) a, JsonVal p )
  => Aeson.Options -> p a a
jsonGeneric opts = jsonTyped $ case (enumIndex @(AllNullary f) @a, gtable @f opts) of
  (Just indexOf, Just table)
    | Aeson.allNullaryToStringTag opts
    , gconCount @f > 1 || Aeson.tagSingleConstructors opts ->
        jsonEnumWith indexOf [(tag, GHC.to (GHC.M1 v)) | (tag, v) <- table]
  _ -> dimap (GHC.unM1 . GHC.from) (GHC.to . GHC.M1) (gsum opts)
{-# INLINE jsonGeneric #-}

-- | Whether a `GHC.Generic` representation's constructors are all nullary.
type AllNullary :: (Type -> Type) -> Bool
type family AllNullary f where
  AllNullary (f GHC.:+: g) = AllNullary f && AllNullary g
  AllNullary (GHC.C1 c GHC.U1) = 'True
  AllNullary f = 'False

{- | The index of an enumeration's constructor, by `Exts.dataToTag#`,
which only enumerations need, since newtypes have no `Exts.DataToTag`.
-}
class EnumTag (enum :: Bool) a where
  enumIndex :: Maybe (a -> Int)
instance Exts.DataToTag a => EnumTag 'True a where
  enumIndex = Just (\a -> Exts.I# (Exts.dataToTag# a))
instance EnumTag 'False a where
  enumIndex = Nothing

gsum :: forall f p x. (GSum f, JsonVal p) => Aeson.Options -> p (f x) (f x)
gsum opts
  | gconCount @f == 1, not (Aeson.tagSingleConstructors opts) = gcons opts
  | Aeson.allNullaryToStringTag opts, Just names <- genum opts = names
  | otherwise = case Aeson.sumEncoding opts of
      Aeson.TaggedObject tagField contentsField ->
        gtagged opts (Text.pack tagField) (Text.pack contentsField)
      Aeson.UntaggedValue -> guntagged opts
      Aeson.ObjectWithSingleField -> gsingleField opts
      Aeson.TwoElemArray -> gtwoElements opts
{-# INLINE gsum #-}

-- | An object, rejecting other properties by `Aeson.rejectUnknownFields`.
gobject
  :: JsonVal p => Aeson.Options -> (forall q. JsonObj p q => q a b) -> p a b
gobject opts obj
  | Aeson.rejectUnknownFields opts = jsonObjectStrict obj
  | otherwise = jsonObject obj
{-# INLINE gobject #-}

class GSum f where
  gconCount :: Int
  -- | The contents of a constructor, by itself.
  gcons :: JsonVal p => Aeson.Options -> p (f x) (f x)
  -- | Constructor names, when all constructors are nullary.
  genum :: JsonVal p => Aeson.Options -> Maybe (p (f x) (f x))
  -- | Constructors, by their names, when all constructors are nullary.
  gtable :: Aeson.Options -> Maybe [(Text, f x)]
  -- | Constructors by `Aeson.TaggedObject`, with tag & contents fields.
  gtagged :: JsonVal p => Aeson.Options -> Text -> Text -> p (f x) (f x)
  -- | Constructors by `Aeson.UntaggedValue`.
  guntagged :: JsonVal p => Aeson.Options -> p (f x) (f x)
  -- | Constructors by `Aeson.ObjectWithSingleField`.
  gsingleField :: JsonVal p => Aeson.Options -> p (f x) (f x)
  -- | Constructors by `Aeson.TwoElemArray`.
  gtwoElements :: JsonVal p => Aeson.Options -> p (f x) (f x)

instance (GSum f, GSum g) => GSum (f GHC.:+: g) where
  gconCount = gconCount @f + gconCount @g
  gcons opts = sumIso >~ gcons opts >+< gcons opts
  genum opts =
    liftA2 (\l r -> sumIso >~ l >+< r) (genum @f opts) (genum @g opts)
  gtable opts = liftA2
    (\l r -> map (fmap GHC.L1) l <> map (fmap GHC.R1) r)
    (gtable @f opts) (gtable @g opts)
  gtagged opts tagField contentsField = sumIso
    >~ gtagged opts tagField contentsField
    >+< gtagged opts tagField contentsField
  guntagged opts = sumIso >~ guntagged opts >+< guntagged opts
  gsingleField opts = sumIso >~ gsingleField opts >+< gsingleField opts
  gtwoElements opts = sumIso >~ gtwoElements opts >+< gtwoElements opts
  {-# INLINE gconCount #-}
  {-# INLINE gcons #-}
  {-# INLINE genum #-}
  {-# INLINE gtable #-}
  {-# INLINE gtagged #-}
  {-# INLINE guntagged #-}
  {-# INLINE gsingleField #-}
  {-# INLINE gtwoElements #-}

sumIso :: Iso' ((f GHC.:+: g) x) (Either (f x) (g x))
sumIso = iso
  (\case GHC.L1 a -> Left a; GHC.R1 b -> Right b)
  (either GHC.L1 GHC.R1)

instance (GHC.Constructor c, GFields f, GContents f, GNullary f)
  => GSum (GHC.C1 c f) where
    gconCount = 1
    gcons opts = GHC.M1 #. contents .# GHC.unM1
      where
        contents
          | gconIsRecord @c = case gfield of
              Just field | Aeson.unwrapUnaryRecords opts -> field
              _ -> gobject opts (gfields opts)
          | otherwise = gcontents
    genum opts = gnullary @f <&> \v ->
      dimap (const ()) (const (GHC.M1 v)) (fromString (gconTag @c opts))
    gtable opts =
      gnullary @f <&> \v -> [(Text.pack (gconTag @c opts), GHC.M1 v)]
    gtagged opts tagField contentsField =
      GHC.M1 #. gobject opts (tag >* contents) .# GHC.unM1
      where
        tag :: (JsonVal p, JsonObj p q) => q () ()
        tag = tagField !: fromString (gconTag @c opts)
        contents :: (JsonVal p, JsonObj p q) => q (f x) (f x)
        contents
          | gconIsRecord @c = gfields opts
          | Just v <- gnullary @f = dimap (const ()) (const v) oneP
          | otherwise = contentsField !: gcontents
    guntagged opts = case gnullary @f of
      Just v | not (gconIsRecord @c) ->
        dimap (const ()) (const (GHC.M1 v)) (fromString (gconTag @c opts))
      _ -> gcons opts
    gsingleField opts =
      jsonTag (Text.pack (gconTag @c opts)) (gcons @(GHC.C1 c f) opts)
    gtwoElements opts = dimap ((),) snd
      (jsonPair (fromString (gconTag @c opts)) (gcons @(GHC.C1 c f) opts))
    {-# INLINE gconCount #-}
    {-# INLINE gcons #-}
    {-# INLINE genum #-}
    {-# INLINE gtable #-}
    {-# INLINE gtagged #-}
    {-# INLINE guntagged #-}
    {-# INLINE gsingleField #-}
    {-# INLINE gtwoElements #-}

-- | A constructor's tag, by `Aeson.constructorTagModifier`.
gconTag :: forall (c :: GHC.Meta). GHC.Constructor c => Aeson.Options -> String
gconTag opts = Aeson.constructorTagModifier opts (gconName @c)

gconName :: forall (c :: GHC.Meta). GHC.Constructor c => String
gconName = GHC.conName (GHC.M1 GHC.U1 :: GHC.C1 c GHC.U1 ())

gconIsRecord :: forall (c :: GHC.Meta). GHC.Constructor c => Bool
gconIsRecord = GHC.conIsRecord (GHC.M1 GHC.U1 :: GHC.C1 c GHC.U1 ())

gselName :: forall (s :: GHC.Meta). GHC.Selector s => String
gselName = GHC.selName (GHC.M1 GHC.U1 :: GHC.S1 s GHC.U1 ())

class GFields f where
  -- | A record's fields, by `Aeson.fieldLabelModifier`.
  gfields :: (JsonVal p, JsonObj p q) => Aeson.Options -> q (f x) (f x)
  -- | A record's field, when it's its only field.
  gfield :: JsonVal p => Maybe (p (f x) (f x))
instance (GHC.Selector s, Json a) => GFields (GHC.S1 s (GHC.K1 i a)) where
  gfields opts = (GHC.M1 . GHC.K1) #. property .# GHC.unK1 . GHC.unM1
    where
      key = Text.pack (Aeson.fieldLabelModifier opts (gselName @s))
      -- An omittable field, by `jsonOmitField`.
      property :: (JsonVal p, JsonObj p q) => q a a
      property = case jsonOmitField @a of
        Just omitted
          | Aeson.allowOmittedFields opts || Aeson.omitNothingFields opts ->
              withPrism omitted $ \omit match ->
                let
                  present a
                    | Aeson.omitNothingFields opts, Right () <- match a =
                        Nothing
                    | otherwise = Just a
                in dimap present (fromMaybe (omit ())) (key ?: json)
        _ -> key !: json
  gfield = Just ((GHC.M1 . GHC.K1) #. json .# GHC.unK1 . GHC.unM1)
  {-# INLINE gfields #-}
  {-# INLINE gfield #-}
instance (GFields f, GFields g) => GFields (f GHC.:*: g) where
  gfields opts = dimap2 (\(a GHC.:*: _) -> a) (\(_ GHC.:*: b) -> b) (GHC.:*:)
    (gfields opts) (gfields opts)
  gfield = Nothing
  {-# INLINE gfields #-}
  {-# INLINE gfield #-}
instance GFields GHC.U1 where
  gfields _ = dimap (const ()) (const GHC.U1) oneP
  gfield = Nothing

class GElements f where
  gelements :: (JsonVal p, JsonTup p q) => q (f x) (f x)
  -- | A single field's grammar, or else `Nothing` for other products.
  gelement :: Maybe (forall p. JsonVal p => p (f x) (f x))
instance Json a => GElements (GHC.S1 s (GHC.K1 i a)) where
  gelements = (GHC.M1 . GHC.K1) #. jsonElem json .# GHC.unK1 . GHC.unM1
  gelement = Just ((GHC.M1 . GHC.K1) #. json .# GHC.unK1 . GHC.unM1)
  {-# INLINE gelements #-}
  {-# INLINE gelement #-}
instance (GElements f, GElements g) => GElements (f GHC.:*: g) where
  gelements = dimap2
    (\(a GHC.:*: _) -> a) (\(_ GHC.:*: b) -> b) (GHC.:*:) gelements gelements
  gelement = Nothing
  {-# INLINE gelements #-}
  {-# INLINE gelement #-}
instance GElements GHC.U1 where
  gelements = dimap (const ()) (const GHC.U1) oneP
  gelement = Nothing

-- | The `GHC.Generic` tuple of a single constructor's positional fields.
gtuple
  :: (GHC.Generic a, GHC.Rep a ~ GHC.D1 d (GHC.C1 c f), GElements f, JsonVal p)
  => p a a
gtuple = dimap (GHC.unM1 . GHC.unM1 . GHC.from) (GHC.to . GHC.M1 . GHC.M1)
  (jsonTuple gelements)
{-# INLINE gtuple #-}

class GContents f where
  gcontents :: JsonVal p => p (f x) (f x)
instance Json a => GContents (GHC.S1 s (GHC.K1 i a)) where
  gcontents = (GHC.M1 . GHC.K1) #. json .# GHC.unK1 . GHC.unM1
  {-# INLINE gcontents #-}
-- | Two fields are a `jsonPair`, & others a `jsonTuple`.
instance (GElements f, GElements g) => GContents (f GHC.:*: g) where
  gcontents :: forall p x. JsonVal p => p ((f GHC.:*: g) x) ((f GHC.:*: g) x)
  gcontents = case gelement @f @x of
    Just a -> case gelement @g @x of
      Just b -> dimap
        (\(x GHC.:*: y) -> (x, y)) (uncurry (GHC.:*:)) (jsonPair a b)
      Nothing -> jsonTuple gelements
    Nothing -> jsonTuple gelements
  {-# INLINE gcontents #-}
instance GContents GHC.U1 where
  gcontents = jsonTuple gelements

class GNullary f where
  gnullary :: Maybe (f x)
instance GNullary GHC.U1 where
  gnullary = Just GHC.U1
instance GNullary (GHC.S1 s f) where
  gnullary = Nothing
  {-# INLINE gnullary #-}
instance GNullary (f GHC.:*: g) where
  gnullary = Nothing
  {-# INLINE gnullary #-}
