{-# LANGUAGE DeriveAnyClass #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE RequiredTypeArguments #-}
-- | Keep constant benchmarks, like `tsTypes`, from being shared.
{-# OPTIONS_GHC -fno-full-laziness #-}
-- | A sum of records, like `Variant`, has partial fields.
{-# OPTIONS_GHC -Wno-partial-fields #-}
module Main (main) where

import Control.DeepSeq (NFData)
import Control.Lens (Prism', prism')
import Control.Lens.Grammar.Json
import Data.Kind (Type)
import Data.SOP (All)
import Control.Lens.Grammar
  (ParsecState (..), orP, unparsecG, (>*), (>*<), (>?))
import Control.Lens.Grammar.TypeScript
import Data.Foldable (toList)
import Data.Sequence qualified as Seq
import Data.Aeson
  ( FromJSON (..), ToJSON (..), Value (..), decode, defaultOptions, encode
  , genericToEncoding, object, (.=)
  )
import Data.Aeson.Encoding (encodingToLazyByteString)
import Data.Aeson.Key qualified as Key
import Data.Aeson.KeyMap (KeyMap)
import Data.Aeson.KeyMap qualified as KeyMap
import Data.Aeson.Types (parseEither)
import Data.ByteString.Lazy (ByteString)
import Data.HashMap.Strict (HashMap)
import Data.HashMap.Strict qualified as HashMap
import Data.Int (Int8)
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Text (Text)
import Data.Text qualified as Text
import Data.Time (UTCTime)
import Data.Time.Clock.POSIX (posixSecondsToUTCTime)
import Data.Word (Word64)
import GHC.Generics (Generic)
import Test.Tasty.Bench

import Documents qualified as Doc

data Person = Person
  { name :: Text
  , age :: Int
  , email :: Maybe Text
  , tags :: [Text]
  , score :: Double
  } deriving stock (Show, Generic)
    deriving anyclass (NFData, Json, FromJSON)

-- | @aeson@ encodes generic types directly, as it recommends.
instance ToJSON Person where toEncoding = genericToEncoding defaultOptions

data Shape = Circle Double | Rectangle Double Double | Point
  deriving stock (Show, Generic)
  deriving anyclass (NFData, Json, FromJSON)
instance ToJSON Shape where toEncoding = genericToEncoding defaultOptions

data Weekday = Monday | Tuesday | Wednesday | Thursday | Friday
  deriving stock (Show, Generic, Enum, Bounded)
  deriving anyclass (NFData, Json, FromJSON)
instance ToJSON Weekday where toEncoding = genericToEncoding defaultOptions

data Rose = Rose Int [Rose]
  deriving stock (Show, Generic)
  deriving anyclass (NFData, Json, FromJSON)
instance ToJSON Rose where toEncoding = genericToEncoding defaultOptions

-- | A wide record, of twenty fields.
data Wide = Wide
  { w01 :: Int, w02 :: Text, w03 :: Bool, w04 :: Double, w05 :: Maybe Int
  , w06 :: Int, w07 :: Text, w08 :: Bool, w09 :: Double, w10 :: Maybe Int
  , w11 :: Int, w12 :: Text, w13 :: Bool, w14 :: Double, w15 :: Maybe Int
  , w16 :: Int, w17 :: Text, w18 :: Bool, w19 :: Double, w20 :: Maybe Int
  } deriving stock (Show, Generic)
    deriving anyclass (NFData, Json, FromJSON)
instance ToJSON Wide where toEncoding = genericToEncoding defaultOptions

-- | A sum of records, tagged objects of their fields.
data Variant
  = Created {vid :: Int, vname :: Text}
  | Updated {vid :: Int, vchanges :: [Text]}
  | Deleted {vid :: Int}
  deriving stock (Show, Generic)
  deriving anyclass (NFData, Json, FromJSON)
instance ToJSON Variant where toEncoding = genericToEncoding defaultOptions

-- | Records nested deeply.
data Deep = Deep {title :: Text, child :: Maybe Deep}
  deriving stock (Show, Generic)
  deriving anyclass (NFData, Json, FromJSON)
instance ToJSON Deep where toEncoding = genericToEncoding defaultOptions

-- | A sum nested in itself, deeply.
data Term = Negate Term | Add Term Term | Literal Int
  deriving stock (Show, Generic)
  deriving anyclass (NFData, Json, FromJSON)
instance ToJSON Term where toEncoding = genericToEncoding defaultOptions

{- | A sum of records by prisms, as "Control.Lens.Grammar.Json" writes one,
of the JSON of @aeson@'s generic tagged objects.
-}
data Figure = Disc {radius :: Double} | Box {width :: Double, height :: Double}
  deriving stock (Show, Generic)
  deriving anyclass (NFData, FromJSON)
instance ToJSON Figure where toEncoding = genericToEncoding defaultOptions
instance Json Figure where
  json = jsonTyped $ orP
    [ _Disc >? jsonObject ("tag" !: "Disc" >* "radius" !: json)
    , _Box >? jsonObject
        ("tag" !: "Box" >* ("width" !: json >*< "height" !: json))
    ]

_Disc :: Prism' Figure Double
_Disc = prism' Disc $ \case
  Disc r -> Just r
  _ -> Nothing

_Box :: Prism' Figure (Double, Double)
_Box = prism' (uncurry Box) $ \case
  Box w h -> Just (w, h)
  _ -> Nothing

-- | Twelve nested pairs, each its own type alias.
type Twice12 = Twice (Twice (Twice (Twice (Twice (Twice (Twice (Twice
  (Twice (Twice (Twice (Twice Double)))))))))))
data Twice a = Twice a a
  deriving stock Generic
  deriving anyclass Json

people :: [Person]
people =
  [ Person
      { name = "person " <> Text.pack (show i)
      , age = i `mod` 90
      , email = if even i then Just (Text.pack ("p" <> show i <> "@x.org"))
          else Nothing
      , tags = ["a", "bb", "ccc"]
      , score = fromIntegral i / 7
      }
  | i <- [1 .. 1000 :: Int]
  ]

shapes :: [Shape]
shapes = take 3000 (cycle [Circle 1.5, Rectangle 2 3, Point])

weekdays :: [Weekday]
weekdays = take 10000 (cycle [minBound .. maxBound])

ints :: [Int]
ints = [1 .. 10000]

doubles :: [Double]
doubles = [fromIntegral i / 7 | i <- [1 .. 10000 :: Int]]

integers :: [Integer]
integers = [2 ^ (100 :: Int) + i | i <- [1 .. 2000]]

word64s :: [Word64]
word64s = [maxBound - i | i <- [1 .. 10000]]

int8s :: [Int8]
int8s = take 10000 (cycle [minBound .. maxBound])

bools :: [Bool]
bools = take 10000 (cycle [True, False])

maybes :: [Maybe Int]
maybes = [if even i then Just i else Nothing | i <- [1 .. 10000]]

tuples :: [(Int, Text, Bool)]
tuples = [(i, Text.pack (show i), even i) | i <- [1 .. 3000]]

texts :: [Text]
texts =
  [ Text.replicate 8 ("text \"" <> Text.pack (show i) <> "\" \\n ")
  | i <- [1 .. 1000 :: Int]
  ]

strings :: [String]
strings = ["string " <> show i | i <- [1 .. 3000 :: Int]]

textMap :: Map Text Int
textMap = Map.fromList [("key" <> Text.pack (show i), i) | i <- [1 .. 1000]]

intMap :: Map Int Text
intMap = Map.fromList [(i, Text.pack (show i)) | i <- [1 .. 1000]]

pairMap :: Map (Int, Int) Bool
pairMap = Map.fromList [((i, i * 2), even i) | i <- [1 .. 1000]]

nested :: [[Int]]
nested = [[i .. i + 99] | i <- [1 .. 100]]

rose :: Rose
rose = grow (6 :: Int) 1
  where
    grow 0 i = Rose i []
    grow n i = Rose i [grow (n - 1) (i * 3 + j) | j <- [0 .. 2]]

wides :: [Wide]
wides =
  [ Wide i t (even i) d m i t (odd i) d m i t (even i) d m i t (odd i) d m
  | i <- [1 .. 500 :: Int]
  , let
      t = "wide " <> Text.pack (show i)
      d = fromIntegral i / 3
      m = if even i then Just i else Nothing
  ]

variants :: [Variant]
variants = take 3000 $ cycle
  [Created 1 "created", Updated 2 ["a", "bb", "ccc"], Deleted 3]

deeps :: [Deep]
deeps = [chain (50 :: Int) i | i <- [1 .. 100 :: Int]]
  where
    chain 0 _ = Deep "leaf" Nothing
    chain n i = Deep (Text.pack (show (n, i))) (Just (chain (n - 1) i))

terms :: [Term]
terms = [term (30 :: Int) i | i <- [1 .. 100]]
  where
    term 0 i = Literal i
    term n i
      | even n = Negate (term (n - 1) i)
      | otherwise = Add (Literal n) (term (n - 1) i)

eithers :: [Either Int Text]
eithers =
  [if even i then Left i else Right (Text.pack (show i)) | i <- [1 .. 5000]]

longTexts :: [Text]
longTexts =
  [ Text.replicate 500 ("line \"" <> Text.pack (show i) <> "\"\t\\ ")
  | i <- [1 .. 10 :: Int]
  ]

hashMap :: HashMap Text Int
hashMap =
  HashMap.fromList [("key" <> Text.pack (show i), i) | i <- [1 .. 1000]]

keyMap :: KeyMap Int
keyMap = KeyMap.fromList
  [(Key.fromText ("key" <> Text.pack (show i)), i) | i <- [1 .. 1000]]

figures :: [Figure]
figures = take 3000 (cycle [Disc 1.5, Box 2 3])

figureMap :: Map Text Figure
figureMap = Map.fromList
  [ ("key" <> Text.pack (show i), if even i then Disc d else Box d 3)
  | i <- [1 .. 1000 :: Int]
  , let d = fromIntegral i / 4
  ]

times :: [UTCTime]
times =
  [posixSecondsToUTCTime (fromIntegral i * 1234.5) | i <- [1 .. 1000 :: Int]]

value :: Value
value = tree (6 :: Int)
  where
    tree 0 = Number 1
    tree n = object
      [ "leaf" .= String "abc"
      , "flag" .= Bool True
      , "children" .= [tree (n - 1), tree (n - 1), Null]
      ]

{- | Compare @aeson@ & `Json` on a dataset,
checking first that they agree on it.
-}
{-# INLINE dataset #-}
dataset
  :: (Json a, ToJSON a, FromJSON a, NFData a) => String -> a -> Benchmark
dataset label a = env agreed $ \ ~(bytes, val) ->
  bgroup label
    [ bgroup "encode"
      [ bench "aeson toEncoding" (nf encode a)
      , bench "Json jsonEncode" (nf (encodingToLazyByteString . jsonEncode) a)
      ]
    , bgroup "toValue"
      [ bench "aeson toJSON" (nf toJSON a)
      , bench "Json jsonPrint" (nf jsonPrint a)
      ]
    , bgroup "fromValue"
      [ bench "aeson parseJSON" (nf (fromValueAeson a) val)
      , bench "Json jsonParse" (nf (fromValueJson a) val)
      ]
    , bgroup "decode"
      [ bench "aeson decode" (nf (decodeAeson a) bytes)
      , bench "Json jsonDecode" (nf (decodeJson a) bytes)
      ]
    ]
  where
    agreed
      | jsonPrint a /= val = disagree "jsonPrint"
      | decode (encodingToLazyByteString (jsonEncode a)) /= Just val =
          disagree "jsonEncode"
      | fmap toJSON (fromValueJson a val) /= Just val = disagree "jsonParse"
      | fmap toJSON (decodeJson a bytes) /= Just val = disagree "jsonDecode"
      | otherwise = pure (bytes, val)
      where
        bytes = encode a
        val = toJSON a
    disagree run = fail (label <> ": " <> run <> " disagrees with aeson")

{- | Compare @aeson@ & `Json` on decoding a dataset's `Value` as text.
Since a `Value`'s keys are sorted, @contents@ come before their @tag@.
-}
{-# INLINE datasetSorted #-}
datasetSorted
  :: (Json a, ToJSON a, FromJSON a, NFData a) => String -> a -> Benchmark
datasetSorted label a = env agreed $ \bytes -> bgroup label
  [ bgroup "decode"
    [ bench "aeson decode" (nf (decodeAeson a) bytes)
    , bench "Json jsonDecode" (nf (decodeJson a) bytes)
    ]
  ]
  where
    agreed
      | fmap toJSON (decodeJson a bytes) /= Just (toJSON a) =
          fail (label <> ": jsonDecode disagrees with aeson")
      | otherwise = pure bytes
      where
        bytes = encode (toJSON a)

{-# INLINE fromValueAeson #-}
fromValueAeson :: FromJSON a => a -> Value -> Maybe a
fromValueAeson _ = either (const Nothing) Just . parseEither parseJSON

{-# INLINE fromValueJson #-}
fromValueJson :: Json a => a -> Value -> Maybe a
fromValueJson _ = either (const Nothing) Just . jsonParse

{-# INLINE decodeAeson #-}
decodeAeson :: FromJSON a => a -> ByteString -> Maybe a
decodeAeson _ = decode

{-# INLINE decodeJson #-}
decodeJson :: Json a => a -> ByteString -> Maybe a
decodeJson _ = either (const Nothing) Just . jsonDecode

main :: IO ()
main = defaultMain
  [ dataset "records" people
  , dataset "sums" shapes
  , dataset "enums" weekdays
  , dataset "ints" ints
  , dataset "doubles" doubles
  , dataset "integers" integers
  , dataset "word64s" word64s
  , dataset "int8s" int8s
  , dataset "bools" bools
  , dataset "maybes" maybes
  , dataset "tuples" tuples
  , dataset "texts" texts
  , dataset "strings" strings
  , dataset "textMap" textMap
  , dataset "intMap" intMap
  , dataset "pairMap" pairMap
  , dataset "nested" nested
  , dataset "rose" rose
  , dataset "times" times
  , dataset "wide" wides
  , dataset "variants" variants
  , dataset "deep" deeps
  , dataset "terms" terms
  , datasetSorted "sumsSorted" shapes
  , datasetSorted "variantsSorted" variants
  , datasetSorted "termsSorted" terms
  , dataset "eithers" eithers
  , dataset "longTexts" longTexts
  , dataset "hashMap" hashMap
  , dataset "keyMap" keyMap
  , dataset "prismSums" figures
  , dataset "prismSumMap" figureMap
  , dataset "value" value
  , dataset "twitter10" Doc.twitter10
  , dataset "twitter100" Doc.twitter100
  , dataset "jp100" Doc.jp100
  , dataset "githubIssues" Doc.githubIssues
  , dataset "geometry" Doc.geoJson
  , dataset "people" Doc.people
  , bgroup "typescript"
    [ bench "records" (nf (tsTypes (type '[Person])) ())
    , bench "sums" (nf (tsTypes [Shape]) ())
    , bench "rose" (nf (tsTypes (type '[Rose])) ())
    , bench "value" (nf (tsTypes [Value]) ())
    , bench "twice12" (nf (tsTypes [Twice12]) ())
    ]
  ]

-- | The TypeScript declarations of types, as text.
{-# NOINLINE tsTypes #-}
tsTypes :: forall (as :: [Type]) -> All Json as => () -> Text.Text
tsTypes as () = Text.pack (tsSource (jsonTsDeclarations as))

-- | Print declarations as tokens, & tokens as characters, by Parsector.
tsSource :: [TsDeclaration] -> String
tsSource declarations = toList $ parsecStream $ unparsecG tsTokensGrammar
  (toList (parsecStream (unparsecG tsGrammar declarations (Seq.empty @TsToken))))
  (Seq.empty @Char)
