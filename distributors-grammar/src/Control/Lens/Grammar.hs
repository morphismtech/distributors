{- |
Module      : Control.Lens.Grammar
Description : grammar hierarchy
Copyright   : (C) 2026 - Eitan Chatav
License     : BSD-style (see the file LICENSE)
Maintainer  : Eitan Chatav <eitan.chatav@gmail.com>
Stability   : provisional
Portability : non-portable

See Chomsky, [On Certain Formal Properties of Grammars]
(https://somr.info/lib/Chomsky_1959.pdf)
-}

module Control.Lens.Grammar
  ( -- * Character class
    SaratiChar (..)
  , saratiCharGrammar
    -- * Regular grammar
  , RegGrammar
  , Lexical
  , SaratiReg (..)
  , saratiRegG
  , saratiRegGrammar
    -- * Context-free grammar
  , Grammar
  , Sarati (..)
  , saratiG
  , saratiGrammar
  , applicativeG
  , transducerG
    -- * Context-sensitive grammar
  , CtxGrammar
  , printG
  , parseG
  , unparseG
  , parsecG
  , unparsecG
  , readG
  , monadG
    -- * Utility
  , putStringLn
    -- * Numeric
  , digitsGrammar
  , signedGrammar
  , intAtBaseGrammar
  , binGrammar
  , octGrammar
  , decGrammar
  , hexGrammar
  , floatGrammar
    -- * Re-exports
  , module X
  ) where

import Control.Applicative
import Control.Lens
import Control.Lens.PartialIso
import Control.Lens.Grammar.BackusNaur
import Control.Lens.Grammar.Machine
import Control.Lens.Grammar.RegEx
import Control.Lens.Grammar.Token
import Control.Lens.Grammar.Symbol
import Control.Lens.Grammar.Try
import Data.Bifunctor.Joker
import Data.Char (chr, digitToInt, intToDigit, ord)
import qualified Data.Map.Strict as Map
import Data.Maybe hiding (mapMaybe)
import Data.Monoid
import Data.Monoid.Disjunctive
import Data.Profunctor.Distributor
import Data.Profunctor.Monoidal.Cocartesian
import Data.Profunctor.Filtrator
import Data.Profunctor.Monadic as X
import Data.Profunctor.Monoidal
import Data.Profunctor.Grammar
import Data.Profunctor.Grammar.Parsector
import Data.Ratio ((%))
import qualified Data.Set as Set
import Data.String
import Data.Void (Void)
import GHC.Exts
import Numeric (showFloat, showHex)
import Prelude hiding (filter)
import Text.ParserCombinators.ReadP (ReadP, readP_to_S)
import Witherable

-- Re-exports
import Control.Applicative as X (Alternative (..))
import Control.Lens.Cons as X
import Control.Lens.Empty as X
import Control.Lens.Grammar.BackusNaur as X
import Control.Lens.Grammar.Machine as X
import Control.Lens.Grammar.RegEx as X
import Control.Lens.Grammar.Symbol as X
import Control.Lens.Grammar.Token as X
import Control.Lens.Grammar.Try as X
import Control.Lens.PartialIso as X
import Control.Lens.Bifocal as X
import Control.Lens.Diopter as X
import Control.Lens.Prismoid as X
import Control.Lens.Varifocal as X
import Control.Monad as X (MonadPlus (..))
import Control.Monad.Fail as X (MonadFail (..))
import Data.Monoid.Disjunctive as X
import Data.Profunctor.Distributor as X
import Data.Profunctor.Monoidal.Cocartesian as X
import Data.Profunctor.Filtrator as X
import Data.Profunctor.Grammar as X
import Data.Profunctor.Grammar.Parsector as X
import Data.Profunctor.Monoidal as X
import Data.Traversable.Homogeneous as X
import Data.Traversable.Homogeneous.Enumerable as X
import Witherable as X (Filterable (..))

-- $setup
-- >>> import Data.String (fromString)
-- >>> import GHC.Exts (toList)

{- |
A regular grammar may be constructed using
`Lexical` and `Alternator` combinators.
Let's see an example using
[semantic versioning](https://semver.org/) syntax.

>>> import Numeric.Natural (Natural)
>>> :{
data SemVer = SemVer          -- e.g., 2.1.5-rc.1+build.123
  { major         :: Natural  -- e.g., 1
  , minor         :: Natural  -- e.g., 2
  , patch         :: Natural  -- e.g., 3
  , preRelease    :: [String] -- e.g., "alpha.1", "rc.2"
  , buildMetadata :: [String] -- e.g., "build.123", "20130313144700"
  }
  deriving (Eq, Ord, Show, Read)
:}

We'd like to define an optic @_SemVer@,
corresponding to the constructor pattern @SemVer@.
You could generate it with the TemplateHaskell combinator,
`makeNestedPrisms`.

@makeNestedPrisms ''SemVer@

Unfortunately, we can't use TemplateHaskell to generate it in [GHCi]
(https://wiki.haskell.org/GHC/GHCi),
which is used to test this documentation.
Here is equivalent Haskell code instead.
Since @SemVer@ has only one constructor,
@_SemVer@ can be an `Control.Lens.Iso.Iso`.

>>> :set -XRecordWildCards
>>> import Control.Lens (Iso', iso)
>>> :{
_SemVer :: Iso' SemVer (Natural, (Natural, (Natural, ([String], [String]))))
_SemVer = iso
  (\SemVer {..} -> (major, (minor, (patch, (preRelease, buildMetadata)))))
  (\(major, (minor, (patch, (preRelease, buildMetadata)))) -> SemVer {..})
:}

Now we can build a `RegGrammar` for @SemVer@ using the "idiom" style of
`Applicative` parsing with a couple modifications.

>>> :{
semverGrammar :: RegGrammar Char SemVer
semverGrammar = _SemVer
  >?  decGrammar
  >*< terminal "." >* decGrammar
  >*< terminal "." >* decGrammar
  >*< optionP _Empty (terminal "-" >* identifiersG)
  >*< optionP _Empty (terminal "+" >* identifiersG)
  where
    identifiersG = sepWith "." (atLeast 1) (someP charG)
    charG = asIn LowercaseLetter
      >|< asIn UppercaseLetter
      >|< asIn DecimalNumber
      >|< token '-'
:}

Instead of using the constructor @SemVer@ with the `Functor` applicator `<$>`,
we use the optic @_SemVer@ we defined and the `Choice` applicator `>?`;
although, we could have used the `Profunctor` applicator `>~` instead,
because @_SemVer@ is an `Control.Lens.Iso.Iso`.

+------------+---------------+
| Functorial | Profunctorial |
+============+===============+
| @SemVer@   | @_SemVer@     |
+------------+---------------+
| `<$>`      | `>?`          |
+------------+---------------+
| `pure`     | `pureP`       |
+------------+---------------+
| `*>`       | `>*`          |
+------------+---------------+
| `<*`       | `*<`          |
+------------+---------------+
| `<*>`      | `>*<`         |
+------------+---------------+
| `empty`    | `falseP`      |
+------------+---------------+
| `<|>`      | `>|<`         |
+------------+---------------+
| @choice@   | `orP`         |
+------------+---------------+
| `many`     | `manyP`       |
+------------+---------------+
| `some`     | `someP`       |
+------------+---------------+
| `optional` | `optionalP`   |
+------------+---------------+

You can generate a t'SaratiReg' from a `RegGrammar`
with `Control.Lens.Grammar.saratiRegG`.

>>> putStringLn (saratiRegG semverGrammar)
[0123456789]+.[0123456789]+.[0123456789]+(-(-|\p{Lu}|\p{Ll}|\p{Nd})+(.(-|\p{Lu}|\p{Ll}|\p{Nd})+)*)?(\+(-|\p{Lu}|\p{Ll}|\p{Nd})+(.(-|\p{Lu}|\p{Ll}|\p{Nd})+)*)?

You can also generate parsers and printers.

>>> [parsed | (parsed, "") <- parseG semverGrammar "2.1.5-rc.1+build.123"]
[SemVer {major = 2, minor = 1, patch = 5, preRelease = ["rc","1"], buildMetadata = ["build","123"]}]

Parsing `uncons`es tokens left-to-right, from the beginning of a string.
Unparsing, on the other hand, `snoc`s tokens left-to-right, to the end of a string.

>>> unparseG semverGrammar (SemVer 1 0 0 ["alpha"] []) "SemVer: " :: Maybe String
Just "SemVer: 1.0.0-alpha"

Printing, on the gripping hand, `cons`es tokens right-to-left, to the beginning of a string.

>>> ($ " is the SemVer.") <$> printG semverGrammar (SemVer 1 2 3 [] []) :: Maybe String
Just "1.2.3 is the SemVer."

`Profunctor`ial combinators give us correct-by-construction invertible parsers.
New `RegGrammar` generators can be defined with new instances of `Lexical` `Alternator`s.
-}
type RegGrammar token a = forall p.
  ( Lexical token p
  , Alternator p
  ) => p a a

{- | Context-free `Grammar`s add three capabilities to `RegGrammar`s,

* `rule` abstraction,
* general recursion,
* and backtracking.

The first two come from the `BackusNaurForm` interface,
and backtracking with `try` comes from the `Tried` interface.

`Control.Lens.Grammar.saratiRegGrammar` and
`Control.Lens.Grammar.saratiGrammar` are examples of context-free
`Grammar`s. Regular expressions are a form of expression algebra.
Let's see a similar but simpler example,
the algebra of arithmetic expressions of natural numbers.

>>> import Numeric.Natural (Natural)
>>> :{
data Arith
  = Num Natural
  | Add Arith Arith
  | Mul Arith Arith
  deriving stock (Eq, Ord, Show, Read)
:}

Here are `Control.Lens.Prism.Prism`s for the constructor patterns.

>>> import Control.Lens (Prism', prism')
>>> :{
_Num :: Prism' Arith Natural
_Num = prism' Num (\case Num n -> Just n; _ -> Nothing)
_Add, _Mul :: Prism' Arith (Arith, Arith)
_Add = prism' (uncurry Add) (\case Add x y -> Just (x,y); _ -> Nothing)
_Mul = prism' (uncurry Mul) (\case Mul x y -> Just (x,y); _ -> Nothing)
:}

Now we can build a `Grammar` for @Arith@
by combining "idiom" style with named `rule`s,
and tying the recursive loop
(caused by parenthesization)
with `ruleRec`.

>>> :{
arithGrammar :: Grammar Char Arith
arithGrammar = ruleRec "arith" sumG
  where
    sumG arith = rule "sum" $
      sepWith "+" (chain1 Left _Add) (prodG arith)
    prodG arith = rule "product" $
      sepWith "*" (chain1 Left _Mul) (factorG arith)
    factorG arith = rule "factor" $
      numberG >|< terminal "(" >* arith *< terminal ")"
    numberG = rule "number" $ _Num >? decGrammar
:}

We can generate grammar strings, printers and parsers from @arithGrammar@.

>>> putStringLn (saratiG arithGrammar)
\q{arith}
{arith} = \q{sum}
{factor} = \q{number}|\(\q{arith}\)
{number} = [0123456789]+
{product} = \q{factor}(\*\q{factor})*
{sum} = \q{product}(\+\q{product})*
>>> [x | (x,"") <- parseG arithGrammar "1+2*3+4"]
[Add (Add (Num 1) (Mul (Num 2) (Num 3))) (Num 4)]
>>> unparseG arithGrammar (Add (Num 1) (Mul (Num 2) (Num 3))) "" :: Maybe String
Just "1+2*3"
>>> do pr <- printG arithGrammar (Num 69); pure (pr "") :: Maybe String
Just "69"

Operator tables with precedence, like @buildExpressionParser@'s,
are built by `withOperators`. For example, an expression grammar
over natural numbers with a postfix factorial @!@ (binding tightest,
and not required to actually compute a factorial), a right-associative
exponent @^@, a left-associative @*@, and left-associative @+@ & @-@
binding loosest:

>>> :{
data Expr
  = Nat Natural
  | Fac Expr
  | Exp Expr Expr
  | Mul Expr Expr
  | Add Expr Expr
  | Sub Expr Expr
  deriving stock (Eq, Ord, Show, Read)
_Nat :: Prism' Expr Natural
_Nat = prism' Nat (\case Nat n -> Just n; _ -> Nothing)
_Fac :: Prism' Expr Expr
_Fac = prism' Fac (\case Fac x -> Just x; _ -> Nothing)
_Exp, _Mul, _Add, _Sub :: Prism' Expr (Expr, Expr)
_Exp = prism' (uncurry Exp) (\case Exp x y -> Just (x,y); _ -> Nothing)
_Mul = prism' (uncurry Mul) (\case Mul x y -> Just (x,y); _ -> Nothing)
_Add = prism' (uncurry Add) (\case Add x y -> Just (x,y); _ -> Nothing)
_Sub = prism' (uncurry Sub) (\case Sub x y -> Just (x,y); _ -> Nothing)
exprGrammar :: Grammar Char Expr
exprGrammar = ruleRec "expr" $ \expr ->
  let atom = rule "atom" $ nat >|< terminal "(" >* expr *< terminal ")"
      nat  = rule "nat"  $ _Nat >? decGrammar
  in withOperators
    [ [ Postfix _Fac (terminal "!") ]
    , [ Infix RightAssoc _Exp (terminal "^") ]
    , [ Infix LeftAssoc _Mul (terminal "*") ]
    , [ Infix LeftAssoc _Add (terminal "+"), Infix LeftAssoc _Sub (terminal "-") ]
    ] atom
:}

The right-associative @^@ groups to the right, @-@ to the left, @*@
binds tighter than @+@, and postfix @!@ binds tighter than @^@:

>>> [e | (e,"") <- parseG exprGrammar "2^3^2"]
[Exp (Nat 2) (Exp (Nat 3) (Nat 2))]
>>> [e | (e,"") <- parseG exprGrammar "3-2-1"]
[Sub (Sub (Nat 3) (Nat 2)) (Nat 1)]
>>> [e | (e,"") <- parseG exprGrammar "2*3+4"]
[Add (Mul (Nat 2) (Nat 3)) (Nat 4)]
>>> [e | (e,"") <- parseG exprGrammar "2*(3+4)"]
[Mul (Nat 2) (Add (Nat 3) (Nat 4))]
>>> [e | (e,"") <- parseG exprGrammar "3!"]
[Fac (Nat 3)]
>>> [e | (e,"") <- parseG exprGrammar "2^3!"]
[Exp (Nat 2) (Fac (Nat 3))]

Being bidirectional, the same grammar prints:

>>> unparseG exprGrammar (Exp (Nat 2) (Exp (Nat 3) (Nat 2))) "" :: Maybe String
Just "2^3^2"
>>> unparseG exprGrammar (Exp (Nat 2) (Fac (Nat 3))) "" :: Maybe String
Just "2^3!"

If all `rule`s are non-recursive, then a `Grammar`
can be rewritten as a `RegGrammar`.
Since Haskell permits general recursion, and `RegGrammar`s are
embedded in Haskell, you can define context-free grammars with them.
But it's recommended to use `Grammar`s for `rule` abstraction
and generator support for `ruleRec`.

-}
type Grammar token a = forall p.
  ( Lexical token p
  , Alternator p
  , forall x y. BackusNaurForm (p x y)
  , forall x y. Tried (p x y)
  ) => p a a

{- | For context-sensitivity,
the `Monadic` interface is used by importing "Data.Profunctor.Monadic.Do"
qualified and using a "bonding" notation which mixes
"idiom" style with qualified do-notation.
Let's use length-encoded vectors of numbers as an example.

>>> import Numeric.Natural (Natural)
>>> import Control.Lens.Iso (Iso', iso)
>>> :set -XRecordWildCards
>>> :{
data LenVec = LenVec {length :: Natural, vector :: [Natural]}
  deriving (Eq, Ord, Show, Read)
_LenVec :: Iso' LenVec (Natural, [Natural])
_LenVec = iso (\LenVec {..} -> (length, vector)) (\(length, vector) -> LenVec {..})
:}

>>> :set -XQualifiedDo
>>> import qualified Data.Profunctor.Monadic.Do as P
>>> :{
lenvecGrammar :: CtxGrammar Char LenVec
lenvecGrammar = _LenVec >? P.do
  let vectorG n = sepWith "," (exactly n) decGrammar
  len <- decGrammar          -- bonds to _LenVec
  terminal ";"               -- doesn't bond
  vectorG (fromIntegral len) -- bonds to _LenVec
:}

The qualified do-notation changes the signature of
@P.@`Data.Profunctor.Monadic.Do.>>=`,
so that we must apply the constructor pattern @_LenVec@
to the do-block with the `>?` applicator.
Any scoped bound action, @var <- action@,
gets "bonded" to the constructor pattern.
Unbound actions, except for the last action in the do-block,
don't get bonded to the pattern.
The last action does get bonded to the pattern.
Any unscoped bound action, @_ <- action@,
also gets bonded to the pattern,
but being unscoped means it isn't added to the context.
If all bound actions are unscoped,
and filtration & failure handling aren't used,
then a `CtxGrammar` can be rewritten as a `Grammar` since it is context-free.
We can't generate a t'Sarati' from a `CtxGrammar` since the `rule`s
aren't static, but dynamic and contextual.
We can generate parsers and printers as expected.

>>> [vec | (vec, "") <- parseG lenvecGrammar "3;1,2,3"] :: [LenVec]
[LenVec {length = 3, vector = [1,2,3]}]
>>> [vec | (vec, "") <- parseG lenvecGrammar "0;1,2,3"] :: [LenVec]
[]
>>> [pr "" | pr <- printG lenvecGrammar (LenVec 2 [6,7])] :: [String]
["2;6,7"]
>>> [pr "" | pr <- printG lenvecGrammar (LenVec 200 [100])] :: [String]
[]

In addition to context-sensitivity via `Monadic` combinators,
`CtxGrammar`s add unrestricted filtration to `Grammar`s.
The `satisfy` combinator is an unrestricted token filter.
And the `satisfied` pattern is used together with the `Choice` &
`Data.Profunctor.Cochoice` applicator `>?<` for unrestricted filtration.

>>> :{
palindromeG :: CtxGrammar Char String
palindromeG = rule "palindrome" $
  satisfied (\wrd -> reverse wrd == wrd) >?< manyP (anyToken @Char)
:}

>>> [pal | word <- ["racecar", "word"], (pal, "") <- parseG palindromeG word]
["racecar"]

Since `CtxGrammar`s are embedded in Haskell,
permitting computable predicates,
and `Filtrator` has a default definition for `Monadic` `Alternator`s,
the context-sensitivity of `CtxGrammar` implies
unrestricted filtration of grammars by computable predicates,
which can recognize the larger class of recursively enumerable languages.

Context-sensitivity can also be optical. A `Varifocal` is an optic
whose shape depends on the foci it builds, as no `Bifocal` can,
applied in a `CtxGrammar` by `contextually`,
or on a `MonadicTrans` profunctor, by `contextuallyT`.
A [heredoc](https://en.wikipedia.org/wiki/Here_document)'s lines are its foci,
its tag, its body, & its tag again, `delimitBy` by the first line
equal to the opening tag, a language which isn't context-free.

>>> :{
data Heredoc = Heredoc String [String] deriving (Eq, Show)
heredocG :: CtxGrammar Char Heredoc
heredocG = lined >~ terminal "<<" >* contextually (delimitBy (==)) lineG
  where
    lineG = manyP (notOneOf "\n") *< terminal "\n"
    lined = iso
      (\(Heredoc tag body) -> tag : body ++ [tag])
      (\case
        tag : rest -> Heredoc tag (if null rest then [] else init rest)
        [] -> Heredoc "" [])
:}

>>> [pr "" | pr <- printG heredocG (Heredoc "EOF" ["hi"])] :: [String]
["<<EOF\nhi\nEOF\n"]
>>> [h | (h, "") <- parseG heredocG "<<EOF\nhi\nEOF\n"]
[Heredoc "EOF" ["hi"]]
>>> parsecResult (parsecG heredocG "<<EOF\nhi\nEOF\n")
Just (Heredoc "EOF" ["hi"])
>>> [pr "" | pr <- printG heredocG (Heredoc "EOF" ["EOF"])] :: [String]
[]

Finally, `CtxGrammar`s support failure reporting and backtracking.
This has no effect on `Control.Lens.Grammar.printG`,
`Control.Lens.Grammar.parseG` or `Control.Lens.Grammar.unparseG`;
but it affects `Control.Lens.Grammar.parsecG`
and `Control.Lens.Grammar.unparsecG`.
For context, an @LL@ grammar can be (un)parsed by an @LL@ parser.
An @LL@ parser (un)parses from left to right,
and constructs leftmost derivations.
An @LL(k)@ parser can look @k@ tokens ahead.
t'Parsor' is an @LL(∞)@ parser.
t'Parsector' is an @LL(1)@ parser.
The backtracking `try` combinator
restores full lookahead to t'Parsector'.
Since both t'Parsor' & t'Parsector' are @LL@ parsers they
diverge if the `CtxGrammar` they're run on is left-recursive.

>>> parsecG (rule "foo" (fail "bar") >|< fail "baz") "abc"
ParsecState {parsecLooked = False, parsecOffset = 0, parsecStream = "abc", parsecFailure = ParsecFailure {parsecExpect = TokenClass {oneOfTokens = fromList "", orTokenTests = fromList []}, parsecLabels = [Node {rootLabel = "foo", subForest = [Node {rootLabel = "bar", subForest = []}]},Node {rootLabel = "baz", subForest = []}]}, parsecResult = Nothing}

>>> parsecG (manyP (token 'a') >*< asIn DecimalNumber) "aaab"
ParsecState {parsecLooked = True, parsecOffset = 3, parsecStream = "b", parsecFailure = ParsecFailure {parsecExpect = TokenClass {oneOfTokens = fromList "a", orTokenTests = fromList [TokenTest {notOneOfTokens = fromList "", andCategoryTest = AsIn DecimalNumber}]}, parsecLabels = []}, parsecResult = Nothing}

>>> unparsecG (tokens "abc") "abx" ""
ParsecState {parsecLooked = True, parsecOffset = 2, parsecStream = "ab", parsecFailure = ParsecFailure {parsecExpect = TokenClass {oneOfTokens = fromList "c", orTokenTests = fromList []}, parsecLabels = []}, parsecResult = Nothing}

-}
type CtxGrammar token a = forall p.
  ( Lexical token p
  , Alternator p
  , Filtrator p
  , forall x. MonadFail (p x)
  , forall x. MonadPlus (p x)
  , forall x y. BackusNaurForm (p x y)
  , forall x y. Tried (p x y)
  ) => p a a

{- |
`Lexical` combinators include `terminal` symbols
and `Tokenized` combinators (including `tokenClass`).
-}
type Lexical token p =
  ( forall x y. (x ~ (), y ~ ()) => TerminalSymbol token (p x y)
  , forall x y. (x ~ token, y ~ token) => Tokenized token (p x y)
  ) :: Constraint

{- | t'SaratiChar' is an embedded domain specific language for
Sarati Level 1 character classes (subsets of Unicode code points).

Since they are strings, they have a string-like interface.

>>> let cls = fromString "[abc]|\\p{Nd}" :: SaratiChar
>>> putStringLn cls
[abc]|\p{Nd}
>>> 'a' =~ cls
True
>>> '7' =~ cls
True
>>> 'z' =~ cls
False

t'SaratiChar' forms a `Tokenized` `BooleanAlgebra`.

>>> notP (oneOf "abc" >|< asIn MathSymbol) :: SaratiChar
"[^abc\\P{Sm}]"
>>> falseP :: SaratiChar
"[]"
>>> trueP :: SaratiChar
"[^]"
-}
newtype SaratiChar = SaratiChar {runSaratiChar :: TokenClass Char}
  deriving newtype
    ( Eq, Ord
    , DisjunctiveMonoid, BooleanAlgebra
    , Tokenized Char
    , Matching Char
    )

{- | t'SaratiReg' is an embedded domain specific language for
Sarati Level 2 regular grammars (without nonterminal references).

Since they are strings, they have a string-like interface.

>>> let rex = fromString "ab|c" :: SaratiReg
>>> putStringLn rex
ab|c
>>> rex
"ab|c"

t'SaratiReg's can be generated from `RegGrammar`s
with `Control.Lens.Grammar.saratiRegG`.

>>> saratiRegG (terminal "a" >* terminal "b" >|< terminal "c")
"ab|c"

t'SaratiReg's are stored as an algebraic datatype, `RegEx` @Char@ @Void@.

>>> runSaratiReg rex
Alternate (Sequence (Class (TokenClass {oneOfTokens = fromList "a", orTokenTests = fromList []})) (Class (TokenClass {oneOfTokens = fromList "b", orTokenTests = fromList []})) []) (Class (TokenClass {oneOfTokens = fromList "c", orTokenTests = fromList []})) []

t'SaratiReg's are similar to regular expression strings in many other
programming languages. We can use them to see if a word and pattern
are `Matching`.

>>> "ab" =~ rex
True
>>> "c" =~ rex
True
>>> "xyz" =~ rex
False

Like `RegGrammar`s, t'SaratiReg's can use all the `Lexical` combinators.
Unlike `RegGrammar`s, instead of using `Monoidal` and `Alternator` combinators,
t'SaratiReg's use `Monoid` and `KleeneStarAlgebra` combinators.

>>> terminal "a" <> terminal "b" >|< terminal "c" :: SaratiReg
"ab|c"
>>> mempty :: SaratiReg
""

Since t'SaratiReg's are a `KleeneStarAlgebra`,
they support Kleene and counted quantifiers.

>>> starK rex
"(ab|c)*"
>>> plusK rex
"(ab|c)+"
>>> optK rex
"(ab|c)?"
>>> quantK 2 (Just 4) rex
"(ab|c){2,4}"

Counts are read up to @1000@, the maximum of this implementation of Sarati,
& a quantifier with greater counts prints as a sequence of those.

>>> fromString "a{1001}" :: SaratiReg
"[]"
>>> quantK 2500 (Just 2500) (token 'a') :: SaratiReg
"(a{1000}){2}a{500}"

Like other regular expression languages, t'SaratiReg's support
character classes.

>>> oneOf "abc" :: SaratiReg
"[abc]"
>>> notOneOf "abc" :: SaratiReg
"[^abc]"

The character classes are used for failure, matching no character or string,
as well as the wildcard, matching any single character.

>>> falseP :: SaratiReg
"[]"
>>> anyToken :: SaratiReg
"[^]"

Additional forms of character classes test for a character's `GeneralCategory`.

>>> asIn LowercaseLetter :: SaratiReg
"\\p{Ll}"
>>> notAsIn Control :: SaratiReg
"\\P{Cc}"

`KleeneStarAlgebra`s support alternation `>|<`,
and the `Tokenized` combinators are all negatable.
However, we'd like to be able to take the
intersection of character classes as well.
t'SaratiReg's can combine characters' `tokenClass`es
using `BooleanAlgebra` combinators.

>>> tokenClass (notOneOf "abc" >&< notOneOf "xyz") :: SaratiReg
"[^abcxyz]"
>>> tokenClass (oneOf "abcxyz" >&< notOneOf "xyz") :: SaratiReg
"[abc]"
>>> tokenClass (notOneOf "#$%" >&< notAsIn Control) :: SaratiReg
"[^#$%\\P{Cc}]"
>>> tokenClass (allP notAsIn [MathSymbol, Control]) :: SaratiReg
"\\P{Sm|Cc}"
>>> tokenClass (notP (oneOf "xyz")) :: SaratiReg
"[^xyz]"

Ill-formed t'SaratiReg's normalize to failure.

>>> fromString ")(" :: SaratiReg
"[]"
-}
newtype SaratiReg = SaratiReg {runSaratiReg :: RegEx Char Void}
  deriving newtype
    ( Eq, Ord
    , Semigroup, Monoid, DisjunctiveMonoid, KleeneStarAlgebra
    , Tokenized Char
    , TerminalSymbol Char
    , Matching String, Tried
    )

{- | t'Sarati' is an embedded domain specific language for
Sarati Level 3 context-free grammars (Backus-Naur forms extended by
regular expressions).

A t'Sarati' consists of a distinguished start expression,
and a map of named `rule`s over @RegEx Char String@.

>>> putStringLn (rule "baz" (terminal "foo" >|< terminal "bar") :: Sarati)
\q{baz}
{baz} = foo|bar

Like t'SaratiReg's they have a string-like interface.

>>> let bnf = fromString "foo|bar" :: Sarati
>>> putStringLn bnf
foo|bar
>>> bnf
"foo|bar"
>>> :type toList bnf
toList bnf :: [Char]

t'Sarati' grammars can be generated from context-free `Grammar`s
with `Control.Lens.Grammar.saratiG`.

>>> :type saratiG saratiGrammar
saratiG saratiGrammar :: Sarati

Like t'SaratiReg's, t'Sarati' can be constructed using
`Lexical`, `Monoid` and `KleeneStarAlgebra` combinators.
But they also support `BackusNaurForm` `rule`s and `ruleRec`s.

>>> putStringLn (rule "baz" (bnf >|< terminal "baz"))
\q{baz}
{baz} = foo|bar|baz
>>> putStringLn (ruleRec "∞-loop" (\x -> x) :: Sarati)
\q{∞-loop}
{∞-loop} = \q{∞-loop}
-}
newtype Sarati = Sarati {runSarati :: Bnf String (RegEx Char String)}
  deriving newtype
    ( Eq, Ord
    , Semigroup, Monoid, DisjunctiveMonoid, KleeneStarAlgebra
    , Tokenized Char
    , TerminalSymbol Char, NonTerminalSymbol
    , BackusNaurForm
    , Matching String, Tried
    )

makeNestedPrisms ''Bnf
makeNestedPrisms ''RegEx
makeNestedPrisms ''CategoryTest
makeNestedPrisms ''GeneralCategory
makeNestedPrisms ''SaratiChar
makeNestedPrisms ''SaratiReg
makeNestedPrisms ''Sarati

{- | `saratiCharGrammar` is a `Grammar` for t'SaratiChar' character classes.

>>> putStringLn (saratiG saratiCharGrammar)
\q{cc}
{cat} = Lu|Ll|Lt|Lm|Lo|Mn|Mc|Me|Nd|Nl|No|Pc|Pd|Ps|Pe|Pi|Pf|Po|Sm|Sc|Sk|So|Zs|Zl|Zp|Cc|Cf|Cs|Co|Cn
{cc} = \q{class-atom}(\|\q{class-atom})*
{char} = [^\(\)\*\+\?\[\\\]\^\{\|\}\P{Zl|Zp|Cc|Cf|Cs}]|\\\q{char-escape}
{char-escape} = [\(\)\*\+\?\[\\\]\^\{\|\}]|\q{char-special}
{char-special} = [afnrtv]|x\{\q{hex-code}\}
{class-atom} = \q{char}|\[\q{char}*\]|\q{class-cat}|\[\^\q{char}*\q{class-cat}?\]
{class-cat} = \\p\{\q{cat}\}|\\P\{\q{cat}(\|\q{cat})*\}
{hex} = [0123456789ABCDEFabcdef]
{hex-code} = 0+\q{hex-nz}?|\q{hex-nz}
{hex-nz} = 1(0\q{hex}{0,4}|[123456789ABCDEFabcdef]\q{hex}{0,3})?|[23456789ABCDEFabcdef]\q{hex}{0,4}
-}
saratiCharGrammar :: Grammar Char SaratiChar
saratiCharGrammar = rule "cc" $
  _SaratiChar . iso classPieces (foldr1 (>|<))
    >~ sepWith "|" (atLeast 1) classG

-- Split a TokenClass into its printable atomic pieces.
classPieces :: TokenClass Char -> [TokenClass Char]
classPieces (TokenClass xs tests)
  | Set.null tests = [TokenClass xs Set.empty]
  | otherwise =
      [TokenClass xs Set.empty | not (Set.null xs)]
      <> [ TokenClass Set.empty (Set.singleton test)
         | test <- Set.toList tests ]

classG :: Grammar Char (TokenClass Char)
classG = rule "class-atom" $ orP
  [ listedOnly >? classOneOfG
  , testOnly >? classNotOneOfG
  ]
  where
    listedOnly = prism' (\xs -> TokenClass xs Set.empty) $ \case
      TokenClass xs tests | Set.null tests -> Just xs
      _ -> Nothing
    testOnly = prism'
      (TokenClass Set.empty . Set.singleton . uncurry TokenTest) $ \case
        TokenClass xs tests
          | Set.null xs, [TokenTest ys test] <- Set.toList tests ->
              Just (ys, test)
        _ -> Nothing

    classCatG = rule "class-cat" $ orP
      [ _AsIn >? terminal "\\p{" >* categoryG *< terminal "}"
      , _NotAsIn . from listed >?
          terminal "\\P{" >* sepWith "|" (atLeast 1) categoryG *< terminal "}"
      ]

    classOneOfG = orP
      [ onlyOne charG
      , terminal "[" >* (listed ~< manyP charG) *< terminal "]"
      ]

    classNotOneOfG = orP
      [ asEmpty >*< classCatG
      , terminal "[^" >* (listed ~< manyP charG) >*<
          optionP (_NotAsIn . _Empty) classCatG *< terminal "]"
      ]

categoryG :: Grammar Char GeneralCategory
categoryG = rule "cat" $ orP
  [ _UppercaseLetter >? terminal "Lu"
  , _LowercaseLetter >? terminal "Ll"
  , _TitlecaseLetter >? terminal "Lt"
  , _ModifierLetter >? terminal "Lm"
  , _OtherLetter >? terminal "Lo"
  , _NonSpacingMark >? terminal "Mn"
  , _SpacingCombiningMark >? terminal "Mc"
  , _EnclosingMark >? terminal "Me"
  , _DecimalNumber >? terminal "Nd"
  , _LetterNumber >? terminal "Nl"
  , _OtherNumber >? terminal "No"
  , _ConnectorPunctuation >? terminal "Pc"
  , _DashPunctuation >? terminal "Pd"
  , _OpenPunctuation >? terminal "Ps"
  , _ClosePunctuation >? terminal "Pe"
  , _InitialQuote >? terminal "Pi"
  , _FinalQuote >? terminal "Pf"
  , _OtherPunctuation >? terminal "Po"
  , _MathSymbol >? terminal "Sm"
  , _CurrencySymbol >? terminal "Sc"
  , _ModifierSymbol >? terminal "Sk"
  , _OtherSymbol >? terminal "So"
  , _Space >? terminal "Zs"
  , _LineSeparator >? terminal "Zl"
  , _ParagraphSeparator >? terminal "Zp"
  , _Control >? terminal "Cc"
  , _Format >? terminal "Cf"
  , _Surrogate >? terminal "Cs"
  , _PrivateUse >? terminal "Co"
  , _NotAssigned >? terminal "Cn"
  ]

data Quant
  = QOpt
  | QStar
  | QPlus
  | QBounds Int (Maybe Int)

-- The greatest count which is read, a power of ten, for `quantifierG`.
maxCount :: Int
maxCount = 1000

quantifierG :: Grammar Char Quant
quantifierG = rule "quantifier" $ orP
  [ qOpt >? terminal "?"
  , qStar >? terminal "*"
  , qPlus >? terminal "+"
  , qBounds >? terminal "{" >*
      (iso toQ fromQ >~ natG >*< optionalP (terminal "," >* optionalP natG))
    *< terminal "}"
  ]
  where
    natG = rule "nat" $ orP
      [ zeroOrPadded >? someP (token '0') >*< optionalP natNzG
      , nonZero >? natNzG
      ]
    -- fewer digits than the greatest count, or its own
    natNzG = rule "nat-nz" $
      _Cons >? oneOf ['1' .. '9']
        >*< mapPrismoid (atMost (length (show maxCount) - 2))
          (oneOf ['0' .. '9'])
      >|< tokens (show maxCount)
    zeroOrPadded = prism'
      (\(_, ds) -> maybe 0 read ds)
      (\n -> if n == 0 then Just ("0", Nothing) else Nothing)
    nonZero = prism' read (\n -> if n > 0 then Just (show n) else Nothing)
    qOpt = prism' (const QOpt) (\case QOpt -> Just (); _ -> Nothing)
    qStar = prism' (const QStar) (\case QStar -> Just (); _ -> Nothing)
    qPlus = prism' (const QPlus) (\case QPlus -> Just (); _ -> Nothing)
    qBounds = prism' (uncurry QBounds)
      (\case QBounds lo hi -> Just (lo, hi); _ -> Nothing)
    toQ (lo, Nothing) = (lo, Just Nothing)
    toQ (lo, Just hi)
      | lo == hi = (lo, Nothing)
      | otherwise = (lo, Just (Just hi))
    fromQ (lo, Nothing) = (lo, Just lo)
    fromQ (lo, Just Nothing) = (lo, Nothing)
    fromQ (lo, Just (Just hi)) = (lo, Just hi)

alternativesOf :: RegEx Char rule -> [RegEx Char rule]
alternativesOf = \case
  Alternate rex0 rex1 rexes -> concatMap pieces (rex0 : rex1 : rexes)
  rex -> pieces rex
  where
    pieces = \case
      Class cls -> Class <$> classPieces cls
      rex -> [rex]

itemsOf :: RegEx Char rule -> [RegEx Char rule]
itemsOf = \case
  SeqEmpty -> []
  Sequence rex0 rex1 rexes -> concatMap countedItems (rex0 : rex1 : rexes)
  rex -> countedItems rex

-- A quantifier by those with counts up to `maxCount`, whose sums are its own.
countedItems :: RegEx Char rule -> [RegEx Char rule]
countedItems = \case
  KleeneQuant lo hi rex
    | lo > maxCount || maybe False (> maxCount) hi ->
        times lo rex <> maybe [KleeneStar rex] (\n -> upTo (n - lo) rex) hi
  rex -> [rex]
  where
    times n rex
      | n <= 0 = []
      | n == 1 = itemsOf rex
      | n <= maxCount = [KleeneQuant n (Just n) rex]
      | otherwise =
          times (n `div` maxCount) (KleeneQuant maxCount (Just maxCount) rex)
            <> times (n `mod` maxCount) rex
    upTo n rex
      | n <= 0 = []
      | n == 1 = [KleeneOpt rex]
      | n <= maxCount = [KleeneQuant 0 (Just n) rex]
      | otherwise =
          times (n `div` maxCount) (KleeneQuant 0 (Just maxCount) rex)
            <> upTo (n `mod` maxCount) rex

splitQuant :: RegEx Char rule -> (RegEx Char rule, Maybe Quant)
splitQuant = \case
  KleeneOpt rex -> (rex, Just QOpt)
  KleeneStar rex -> (rex, Just QStar)
  KleenePlus rex -> (rex, Just QPlus)
  KleeneQuant lo hi rex -> (rex, Just (QBounds (max 0 lo) (max 0 <$> hi)))
  rex -> (rex, Nothing)

applyQuant :: Eq rule => (RegEx Char rule, Maybe Quant) -> RegEx Char rule
applyQuant (rex, mq) = case mq of
  Nothing -> rex
  Just QOpt -> optK rex
  Just QStar -> starK rex
  Just QPlus -> plusK rex
  Just (QBounds lo hi) -> quantK lo hi rex

{- | `saratiRegGrammar` is a context-free `Grammar` for t'SaratiReg's.
It can't be a `RegGrammar`, since t'SaratiReg's include parenthesization.
But [balanceBy parentheses](https://en.wikipedia.org/wiki/Dyck_language)
are a context-free language.

>>> putStringLn (saratiG saratiRegGrammar)
\q{rg}
{cat} = Lu|Ll|Lt|Lm|Lo|Mn|Mc|Me|Nd|Nl|No|Pc|Pd|Ps|Pe|Pi|Pf|Po|Sm|Sc|Sk|So|Zs|Zl|Zp|Cc|Cf|Cs|Co|Cn
{char} = [^\(\)\*\+\?\[\\\]\^\{\|\}\P{Zl|Zp|Cc|Cf|Cs}]|\\\q{char-escape}
{char-escape} = [\(\)\*\+\?\[\\\]\^\{\|\}]|\q{char-special}
{char-special} = [afnrtv]|x\{\q{hex-code}\}
{class-atom} = \q{char}|\[\q{char}*\]|\q{class-cat}|\[\^\q{char}*\q{class-cat}?\]
{class-cat} = \\p\{\q{cat}\}|\\P\{\q{cat}(\|\q{cat})*\}
{hex} = [0123456789ABCDEFabcdef]
{hex-code} = 0+\q{hex-nz}?|\q{hex-nz}
{hex-nz} = 1(0\q{hex}{0,4}|[123456789ABCDEFabcdef]\q{hex}{0,3})?|[23456789ABCDEFabcdef]\q{hex}{0,4}
{nat} = 0+\q{nat-nz}?|\q{nat-nz}
{nat-nz} = [123456789][0123456789]{0,2}|1000
{quantifier} = [\*\+\?]|\{\q{nat}(,\q{nat}?)?\}
{rg} = \q{rg-seq}(\|\q{rg-seq})*
{rg-atom} = \q{class-atom}|\(\q{rg}\)
{rg-expr} = \q{rg-atom}\q{quantifier}?
{rg-seq} = \q{rg-expr}*
-}
saratiRegGrammar :: Grammar Char SaratiReg
saratiRegGrammar = _SaratiReg >~ ruleRec "rg" (\rg ->
  let
    altG = iso alternativesOf (foldr1 (>|<))
      >~ sepWith "|" (atLeast 1) seqG
    seqG = rule "rg-seq" $ iso itemsOf mconcat >~ manyP exprG
    exprG = rule "rg-expr" $
      iso splitQuant applyQuant >~ atomG >*< optionalP quantifierG
    atomG = rule "rg-atom" $ orP
      [ _Class >? classG
      , terminal "(" >* rg *< terminal ")"
      ]
  in altG)

cfgExprG :: Grammar Char (RegEx Char String)
cfgExprG = ruleRec "cfg-rhs" (\rhs ->
  let
    altG = iso alternativesOf (foldr1 (>|<))
      >~ sepWith "|" (atLeast 1) seqG
    seqG = rule "cfg-seq" $ iso itemsOf mconcat >~ manyP exprG
    exprG = rule "cfg-expr" $
      iso splitQuant applyQuant >~ atomG >*< optionalP quantifierG
    atomG = rule "cfg-atom" $ orP
      [ _NonTerminal >? terminal "\\q" >* nonterminalG
      , _Class >? classG
      , terminal "(" >* rhs *< terminal ")"
      ]
  in altG)

nonterminalG :: Grammar Char String
nonterminalG = rule "rule-name" $
  terminal "{" >* manyP charG *< terminal "}"

charG :: Grammar Char Char
charG = rule "char" $
  tokenClass
    ( notOneOf charsReserved
      >&< allP notAsIn
        [LineSeparator, ParagraphSeparator, Control, Format, Surrogate]
    )
  >|< terminal "\\" >* charEscapeG
  where
    charEscapeG = rule "char-escape" $
      oneOf charsReserved >|< charSpecialG

    charsReserved = "()*+?[\\]^{|}"

    charSpecialG = rule "char-special" $ orP
      [ only c >? terminal [e] | (c, e) <- zip "\a\t\n\v\f\r" "atnvfr" ]
      >|< terminal "x{" >* hexCodeG *< terminal "}"

    hexCodeG = rule "hex-code" $ orP
      [ zeroOrPadded >? someP (token '0') >*< optionalP hexNzG
      , nonZeroHex >? hexNzG
      ]

    hexNzG = rule "hex-nz" $ orP
      [ _Cons >? token '1' >*<
          optionP _Empty (orP
            [ _Cons >? token '0' >*< mapPrismoid (atMost 4) hexG
            , _Cons >? oneOf "123456789abcdefABCDEF"
                >*< mapPrismoid (atMost 3) hexG
            ])
      , _Cons >? oneOf "23456789abcdefABCDEF"
          >*< mapPrismoid (atMost 4) hexG
      ]

    hexG = rule "hex" $ oneOf "0123456789abcdefABCDEF"

    readHexInt = foldl' (\acc d -> acc * 16 + digitToInt d) 0

    zeroOrPadded = prism'
      (\(_, ms) -> maybe '\NUL' (chr . readHexInt) ms)
      (\c -> if c == '\NUL' then Just ("0", Nothing) else Nothing)

    nonZeroHex = prism'
      (chr . readHexInt)
      (\c -> if c /= '\NUL' then Just (showHex (ord c) "") else Nothing)

{- |
`saratiGrammar` is a context-free `Grammar` for t'Sarati' grammars.
That means that it can generate a self-hosted definition.

>>> putStringLn (saratiG saratiGrammar)
\q{cfg}
{cat} = Lu|Ll|Lt|Lm|Lo|Mn|Mc|Me|Nd|Nl|No|Pc|Pd|Ps|Pe|Pi|Pf|Po|Sm|Sc|Sk|So|Zs|Zl|Zp|Cc|Cf|Cs|Co|Cn
{cfg} = \q{cfg-rhs}(\n\q{rule-def})*\n?
{cfg-atom} = \\q\q{rule-name}|\q{class-atom}|\(\q{cfg-rhs}\)
{cfg-expr} = \q{cfg-atom}\q{quantifier}?
{cfg-rhs} = \q{cfg-seq}(\|\q{cfg-seq})*
{cfg-seq} = \q{cfg-expr}*
{char} = [^\(\)\*\+\?\[\\\]\^\{\|\}\P{Zl|Zp|Cc|Cf|Cs}]|\\\q{char-escape}
{char-escape} = [\(\)\*\+\?\[\\\]\^\{\|\}]|\q{char-special}
{char-special} = [afnrtv]|x\{\q{hex-code}\}
{class-atom} = \q{char}|\[\q{char}*\]|\q{class-cat}|\[\^\q{char}*\q{class-cat}?\]
{class-cat} = \\p\{\q{cat}\}|\\P\{\q{cat}(\|\q{cat})*\}
{hex} = [0123456789ABCDEFabcdef]
{hex-code} = 0+\q{hex-nz}?|\q{hex-nz}
{hex-nz} = 1(0\q{hex}{0,4}|[123456789ABCDEFabcdef]\q{hex}{0,3})?|[23456789ABCDEFabcdef]\q{hex}{0,4}
{nat} = 0+\q{nat-nz}?|\q{nat-nz}
{nat-nz} = [123456789][0123456789]{0,2}|1000
{quantifier} = [\*\+\?]|\{\q{nat}(,\q{nat}?)?\}
{rule-def} = \q{rule-name} = \q{cfg-rhs}
{rule-name} = \{\q{char}*\}
-}
saratiGrammar :: Grammar Char Sarati
saratiGrammar = rule "cfg" $ _Sarati . _Bnf >~
  cfgExprG >*<
    (iso Map.toAscList (Map.fromListWith (flip (>|<))) >~ manyP
      (terminal "\n" >* rule "rule-def"
        (nonterminalG *< terminal " = " >*< cfgExprG)))
  *< mapPrismoid skippedOptional (terminal "\n")


{- | `saratiRegG` generates a t'SaratiReg' from a regular grammar.
Since context-free `Grammar`s and `CtxGrammar`s aren't necessarily regular,
the type system will prevent `saratiRegG` from being applied to them.
-}
saratiRegG :: RegGrammar Char a -> SaratiReg
saratiRegG rex = runGrammor rex

{- | `saratiG` generates a t'Sarati' grammar from a context-free `Grammar`.
Since `CtxGrammar`s aren't context-free,
the type system will prevent `saratiG` from being applied to a `CtxGrammar`.
It can apply to a `RegGrammar`.
-}
saratiG :: Grammar Char a -> Sarati
saratiG bnf = runGrammor bnf

{- | Compile a `Grammar` into a t'Transducer'.

>>> let regexMachine = transducerG @Char saratiRegGrammar

A transducer is a form of finite state machine,
usable as an intermediary for further generators like
`=~`, `expectNext`, `languageSample`, `parseForest` & `unreachableRules`.

>>> import Test.QuickCheck
>>> let regexLang = languageSample @Char regexMachine
>>> words100 <- generate (take 100 <$> regexLang)
>>> quickCheck (property (all (=~ regexMachine) words100))
+++ OK, passed 100 tests.
>>> import Control.Monad.State
>>> import System.Random
>>> let gen = mkStdGen 69
>>> evalState (take 15 <$> regexLang) gen
["","\776269","|","\450350\249908","\770923?","\1026934|","()","[]","\\^","\\r","|\199942","||","\888694\310055\919052","\561306\49903?","\94503\874056|"]

>>> import Data.Tree (drawForest)

@>>> let (forest, _) = parseForest regexMachine "xy|z" in putStr (drawForest (map (fmap show) forest))
("rg",0,4,"xy|z")
|
+- ("rg-seq",0,2,"xy")
|  |
|  +- ("rg-expr",0,1,"x")
|  |  |
|  |  `- ("rg-atom",0,1,"x")
|  |     |
|  |     `- ("class-atom",0,1,"x")
|  |        |
|  |        `- ("char",0,1,"x")
|  |
|  `- ("rg-expr",1,2,"y")
|     |
|     `- ("rg-atom",1,2,"y")
|        |
|        `- ("class-atom",1,2,"y")
|           |
|           `- ("char",1,2,"y")
|
`- ("rg-seq",3,4,"z")
   |
   `- ("rg-expr",3,4,"z")
      |
      `- ("rg-atom",3,4,"z")
         |
         `- ("class-atom",3,4,"z")
            |
            `- ("char",3,4,"z")
@

-}
transducerG :: Categorized token => Grammar token a -> Transducer token
transducerG bnf = transducer (runGrammor bnf)

{- | `printG` generates a printer from a `CtxGrammar`.
Since both `RegGrammar`s and context-free `Grammar`s are `CtxGrammar`s,
the type system will allow `printG` to be applied to them.
Running the printer on a syntax value returns a function
that `cons`es tokens at the beginning of an input string,
from right to left.
-}
printG
  :: Cons string string token token
  => (IsList string, Item string ~ token, Categorized token)
  => (Alternative m, Monad m, Filterable m)
  => CtxGrammar token a
  -> a {- ^ syntax -}
  -> m (string -> string)
printG printor = printP printor

{- | `parseG` generates a parser from a @LL(∞)@ `CtxGrammar`.
Since both `RegGrammar`s and context-free `Grammar`s are `CtxGrammar`s,
the type system will allow `parseG` to be applied to them.
Running the parser on an input string value `uncons`es
tokens from the beginning of an input string from left to right,
returning a syntax value and the remaining output string.
-}
parseG
  :: (Cons string string token token, Snoc string string token token)
  => (IsList string, Item string ~ token, Categorized token)
  => (Alternative m, Monad m, Filterable m)
  => CtxGrammar token a
  -> string {- ^ input -}
  -> m (a, string)
parseG parsor = parseP parsor

{- | `unparseG` generates a printer from a @LL(∞)@ `CtxGrammar`.
Since both `RegGrammar`s and context-free `Grammar`s are `CtxGrammar`s,
the type system will allow `unparseG` to be applied to them.
Running the printer on a syntax value and an input string
`snoc`s tokens at the end of the string, from left to right,
returning the output string.
Print to a string with a constant time `snoc`, like a
@Data.Sequence.Seq@, since a list's `snoc` is linear,
making printing to a `String` quadratic.
-}
unparseG
  :: (Cons string string token token, Snoc string string token token)
  => (IsList string, Item string ~ token, Categorized token)
  => (Alternative m, Monad m, Filterable m)
  => CtxGrammar token a
  -> a {- ^ syntax -}
  -> string {- ^ input -}
  -> m string
unparseG parsor = unparseP parsor

{- | `parsecG` generates a parser from a @LL(1)@ `CtxGrammar`,
with `try` for restoring full @LL(∞)@ lookahead.
Since both `RegGrammar`s and context-free `Grammar`s are `CtxGrammar`s,
the type system will allow `parsecG` to be applied to them.
Running the parser on an input string value `uncons`es
tokens from the beginning of an input string from left to right,
returning `parsecResult` as `Nothing` on failure or `Just`
an output syntax value, with parse failure stored in `parsecFailure`,
and a remaining output `parsecStream`.
-}
parsecG
  :: (Cons string string token token, Snoc string string token token)
  => (Item string ~ token, Categorized token)
  => CtxGrammar token a
  -> string {- ^ input -}
  -> ParsecState string a
parsecG parsector = parsecP parsector

{- | `unparsecG` generates a printer from a @LL(1)@ `CtxGrammar`,
with `try` for restoring full @LL(∞)@ lookahead.
Since both `RegGrammar`s and context-free `Grammar`s are `CtxGrammar`s,
the type system will allow `unparsecG` to be applied to them.
Running the printer on a syntax value and an input string
`snoc`s tokens at the end of the string, from left to right,
returning `parsecResult` as `Nothing` on failure or `Just`
the input syntax value, with print success stored in `parsecStream`.
Print to a string with a constant time `snoc`, like a
@Data.Sequence.Seq@, since a list's `snoc` is linear,
making printing to a `String` quadratic.
-}
unparsecG
  :: (Cons string string token token, Snoc string string token token)
  => (Item string ~ token, Categorized token)
  => CtxGrammar token a
  -> a {- ^ syntax -}
  -> string {- ^ input -}
  -> ParsecState string a
unparsecG parsector = unparsecP parsector

{- | Generate any `Applicative` parser backend
from a `Grammar` with `applicativeG`.
It works the same way as `monadG`,
for parsers without `Monad` instances.
That permits backends to use algorithms
that can only parse context-free `Grammar`s.
-}
applicativeG
  :: ( Alternative f
     , Tokenized token (f token)
     , TerminalSymbol token (f ())
     , forall x. BackusNaurForm (f x)
     , forall x. Tried (f x)
     )
  => Grammar token a -- ^ context-free grammar
  -> f a
applicativeG joker = runJoker joker

{- | Generate a `ReadP` backend from a `CtxGrammar` `Char`. -}
readG :: CtxGrammar Char a -> ReadP a
readG joker = monadG joker

{- | Generate any parser `Monad` backend
from a `CtxGrammar` with `monadG`.
Let's see how to do this without orphan instances,
using the Megaparsec library.

@
import qualified Text.Megaparsec as M
import qualified Text.Megaparsec.Char as M
import Control.Lens.Grammar

newtype WrapMega a = WrapMega {unwrapMega :: M.Parsec String String a}
  deriving newtype
    ( Functor, Applicative, Alternative
    , Monad, MonadPlus, MonadFail
    )
instance TerminalSymbol Char (WrapMega ()) where
  terminal str = WrapMega (M.chunk str *> pure ())
instance Tokenized Char (WrapMega Char) where
  anyToken = WrapMega M.anySingle
  token = WrapMega . M.single
  oneOf = WrapMega . M.oneOf
  notOneOf = WrapMega . M.noneOf
  asIn cat = WrapMega $ M.label ("in category " ++ show cat) (M.satisfy (asIn cat))
  notAsIn cat = WrapMega $ M.label ("not in category " ++ show cat) (M.satisfy (notAsIn cat))
  tokenClass cls = WrapMega $ M.label (show cls) (M.satisfy (tokenClass cls))
instance BackusNaurForm (WrapMega a) where
  rule lbl (WrapMega p) = WrapMega (M.label lbl p)
  ruleRec lbl = rule lbl . fix
instance Filterable WrapMega where
  catMaybes m = m >>= maybe (fail "unrestricted filtration") pure
instance Tried (WrapMega a) where
  try (WrapMega p) = WrapMega (M.try p)

megaparsecG
  :: CtxGrammar Char a
  -> M.Parsec String String a
megaparsecG gram = unwrapMega (monadG gram)
@

-}
monadG
  :: ( MonadFail m
     , MonadPlus m
     , Filterable m
     , Tokenized token (m token)
     , TerminalSymbol token (m ())
     , forall x. BackusNaurForm (m x)
     , forall x. Tried (m x)
     )
  => CtxGrammar token a -- ^ context-sensitive grammar
  -> m a
monadG joker = runJoker joker

{- | `putStringLn` is a utility that generalizes `putStrLn`
to string-like interfaces such as t'SaratiChar', t'SaratiReg' and t'Sarati'.
-}
putStringLn :: (IsList string, Item string ~ Char) => string -> IO ()
putStringLn = putStrLn . toList

{- | Non-empty sequence of ASCII decimal digits,
corresponding to `Numeric.lexDigits`.

>>> saratiRegG digitsGrammar
"[0123456789]+"
>>> parsecResult (parsecG digitsGrammar "0123abc")
Just "0123"
>>> ($ "") <$> printG digitsGrammar "0123" :: Maybe String
Just "0123"
-}
digitsGrammar :: RegGrammar Char String
digitsGrammar = someP (oneOf "0123456789")

{- | Add an optional leading @-@ sign to an unsigned numeric grammar,
corresponding to `Numeric.readSigned` and `Numeric.showSigned`.

>>> saratiRegG (signedGrammar (decGrammar @Integer))
"-?[0123456789]+"
>>> ($ "") <$> printG (signedGrammar (decGrammar @Integer)) (-42) :: Maybe String
Just "-42"
>>> parsecResult (parsecG (signedGrammar (decGrammar @Integer)) "-42")
Just (-42)

The least value of a bounded type, whose negation is itself,
is printed & parsed too, so long as the unsigned grammar does so.

>>> ($ "") <$> printG (signedGrammar (decGrammar @Int)) minBound :: Maybe String
Just "-9223372036854775808"
-}
signedGrammar
  :: (Ord a, Num a, TerminalSymbol Char (p () ()), Distributor p)
  => p a a -> p a a
signedGrammar posG = iso toSigned fromSigned >~
  optionalP (terminal "-") >*< posG
  where
    fromSigned (Just (), n) = negate n
    fromSigned (Nothing, n) = n
    toSigned n
      | n < 0 = (Just (), negate n)
      | otherwise = (Nothing, n)

{- | Unsigned integral grammar in an arbitrary radix @>= 2@,
corresponding to `Numeric.readInt` and `Numeric.showIntAtBase`.
Returns `falseP` if the radix is less than @2@, and refuses to print
negative numbers, except the least of a bounded type, whose negation is itself.
That prints as its absolute value, which parses as it, so that
`signedGrammar` can print it.

>>> let d3 = orP [only i >? terminal (show i) | i <- [0 .. 2]]
>>> let base3 = intAtBaseGrammar @Integer 3 d3
>>> ($ "") <$> printG base3 42 :: Maybe String
Just "1120"
>>> parsecResult (parsecG base3 "1120")
Just 42
-}
intAtBaseGrammar
  :: (Integral a, Alternator p)
  => a -- ^ radix (must be @>= 2@)
  -> p Int Int -- ^ digit grammar
  -> p a a
intAtBaseGrammar base digitG
  | base < 2 = falseP
  | otherwise = prism' fromDigits toDigits >? someP digitG
  where
    fromDigits = foldl' (\acc d -> acc * base + fromIntegral d) 0
    toDigits n
      | n < 0 && negate n /= n = Nothing
      | n == 0 = Just [0]
      | otherwise = Just (go n [])
      where
        go 0 acc = acc
        go m acc = case quotRem m base of
          (q, r) -> go q (abs (fromIntegral r) : acc)

-- | Single digit grammar for a radix @b <= 16@ over the given characters.
baseDigitG :: Int -> String -> RegGrammar Char Int
baseDigitG b cs = prism' digitToInt
  (\n -> if n >= 0 && n < b then Just (intToDigit n) else Nothing)
  >? oneOf cs

{- | Unsigned binary integer grammar,
corresponding to `Numeric.readBin` and `Numeric.showBin`.

>>> saratiRegG (binGrammar @Integer)
"[01]+"
>>> ($ "") <$> printG (binGrammar @Integer) 42 :: Maybe String
Just "101010"
>>> parsecResult (parsecG (binGrammar @Integer) "101010")
Just 42
-}
binGrammar :: Integral a => RegGrammar Char a
binGrammar = intAtBaseGrammar 2 (baseDigitG 2 "01")

{- | Unsigned octal integer grammar,
corresponding to `Numeric.readOct` and `Numeric.showOct`.

>>> saratiRegG (octGrammar @Integer)
"[01234567]+"
>>> ($ "") <$> printG (octGrammar @Integer) 42 :: Maybe String
Just "52"
>>> parsecResult (parsecG (octGrammar @Integer) "52")
Just 42
-}
octGrammar :: Integral a => RegGrammar Char a
octGrammar = intAtBaseGrammar 8 (baseDigitG 8 "01234567")

{- | Unsigned decimal integer grammar,
corresponding to `Numeric.readDec` and `Numeric.showInt`.

>>> saratiRegG (decGrammar @Integer)
"[0123456789]+"
>>> ($ "") <$> printG (decGrammar @Integer) 42 :: Maybe String
Just "42"
>>> parsecResult (parsecG (decGrammar @Integer) "0042")
Just 42
-}
decGrammar :: Integral a => RegGrammar Char a
decGrammar = intAtBaseGrammar 10 (baseDigitG 10 "0123456789")

{- | Unsigned hexadecimal integer grammar (case-insensitive on parse,
lowercase on print), corresponding to `Numeric.readHex` and `Numeric.showHex`.

>>> saratiRegG (hexGrammar @Integer)
"[0123456789ABCDEFabcdef]+"
>>> ($ "") <$> printG (hexGrammar @Integer) 255 :: Maybe String
Just "ff"
>>> parsecResult (parsecG (hexGrammar @Integer) "FF")
Just 255
-}
hexGrammar :: Integral a => RegGrammar Char a
hexGrammar = intAtBaseGrammar 16 $ orP
  [ baseDigitG 16 "0123456789abcdef"
  , prism' digitToInt (const Nothing) >? oneOf "ABCDEF"
  ]

{- | Unsigned floating-point grammar in decimal or scientific notation,
corresponding to `Numeric.readFloat` and `Numeric.showFloat`.
Refuses to print negative values, @NaN@, or infinities.

>>> saratiRegG (floatGrammar @Double)
"[0123456789]+(.[0123456789]+)?([Ee][\\+-]?[0123456789]+)?"
>>> ($ "") <$> printG (floatGrammar @Double) 3.14 :: Maybe String
Just "3.14"
>>> parsecResult (parsecG (floatGrammar @Double) "1.5e-2")
Just 1.5e-2
-}
floatGrammar :: forall a. RealFloat a => RegGrammar Char a
floatGrammar = prism' fromParts toParts >?
  digitsGrammar
    >*< optionalP (terminal "." >* digitsGrammar)
    >*< optionalP (expMarker >* (optSign >*< digitsGrammar))
  where
    expMarker = orP
      [ only () >? terminal "e"
      , prism' (const ()) (const Nothing) >? terminal "E"
      ]
    optSign = orP
      [ only True >? terminal "-"
      , prism' (const False) (const Nothing) >? terminal "+"
      , only False >? oneP
      ]
    toParts x
      | isNaN x || isInfinite x || x < 0 = Nothing
      | otherwise = Just (splitFloat (showFloat (abs x) ""))
    splitFloat str =
      let
        (mantissa, expRest) = break (\c -> c == 'e' || c == 'E') str
        (intPart, fracRest) = break (== '.') mantissa
        mFrac = case fracRest of
          '.' : ds | not (null ds) -> Just ds
          _ -> Nothing
        mExp = case expRest of
          _ : '-' : ds -> Just (True, ds)
          _ : '+' : ds -> Just (False, ds)
          _ : ds -> Just (False, ds)
          [] -> Nothing
      in (intPart, (mFrac, mExp))
    fromParts (intPart, (mFrac, mExp)) =
      let
        parseDec = foldl' (\acc c -> acc * 10 + toInteger (digitToInt c)) 0
        rawExp = case mExp of
          Nothing -> 0
          Just (neg, ds) ->
            let n = parseDec ds in if neg then negate n else n
        fracLen = toInteger (maybe 0 length mFrac)
        sig0 = dropWhile (== '0') (intPart <> fromMaybe "" mFrac)
        (zeros, sigRev) = span (== '0') (reverse sig0)
        sig = reverse sigRev
        effExp = rawExp - fracLen + toInteger (length zeros)
        numSig = toInteger (length sig)
        (minB, maxB) = floatRange (undefined :: a)
        digitsB = toInteger (floatDigits (undefined :: a))
      in case sig of
        [] -> 0
        _
          | effExp + numSig - 1 > toInteger maxB -> 1 / 0
          | effExp + numSig < toInteger minB - digitsB - 2 -> 0
          | effExp >= 0 ->
              fromRational (fromInteger (parseDec sig * 10 ^ effExp))
          | otherwise ->
              fromRational (parseDec sig % (10 ^ negate effExp))

instance IsList SaratiChar where
  type Item SaratiChar = Char
  fromList
    = fromMaybe falseP
    . listToMaybe
    . mapMaybe prsF
    . readP_to_S (readG saratiCharGrammar)
    where
      prsF (cls,"") = Just cls
      prsF _ = Nothing
  toList
    = maybe "[]" ($ "")
    . printP saratiCharGrammar
instance IsString SaratiChar where
  fromString = fromList
instance Show SaratiChar where
  showsPrec precision = showsPrec precision . toList
instance Read SaratiChar where
  readsPrec = readsGrammar saratiCharGrammar

instance IsList SaratiReg where
  type Item SaratiReg = Char
  fromList
    = fromMaybe falseP
    . listToMaybe
    . mapMaybe prsF
    . readP_to_S (readG saratiRegGrammar)
    where
      prsF (rex,"") = Just rex
      prsF _ = Nothing
  toList
    = maybe "[]" ($ "")
    . printP saratiRegGrammar
instance IsString SaratiReg where
  fromString = fromList
instance Show SaratiReg where
  showsPrec precision = showsPrec precision . toList
instance Read SaratiReg where
  readsPrec = readsGrammar saratiRegGrammar
instance IsList Sarati where
  type Item Sarati = Char
  fromList
    = fromMaybe falseP
    . listToMaybe
    . mapMaybe prsF
    . readP_to_S (readG saratiGrammar)
    where
      prsF (cfg,"") = Just cfg
      prsF _ = Nothing
  toList
    = maybe "[]" ($ "")
    . printP saratiGrammar
instance IsString Sarati where
  fromString = fromList
instance Show Sarati where
  showsPrec precision = showsPrec precision . toList
instance Read Sarati where
  readsPrec = readsGrammar saratiGrammar

{- | Read a string literal, as `String`'s `readsPrec` does,
& its text by a `Grammar`, so that @read . show = id@.
-}
readsGrammar :: Grammar Char a -> Int -> ReadS a
readsGrammar grammar precision str =
  [ (a, rest)
  | (text, rest) <- readsPrec @String precision str
  , a <- take 1 [a | (a, "") <- readP_to_S (readG grammar) text]
  ]
