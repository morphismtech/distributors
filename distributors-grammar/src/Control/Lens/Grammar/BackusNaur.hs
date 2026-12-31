{- |
Module      : Control.Lens.Grammar.BackusNaur
Description : Backus-Naur forms & pattern matching
Copyright   : (C) 2026 - Eitan Chatav
License     : BSD-style (see the file LICENSE)
Maintainer  : Eitan Chatav <eitan.chatav@gmail.com>
Stability   : provisional
Portability : non-portable

See Naur & Backus, et al.
[Report on the Algorithmic Language ALGOL 60]
(https://softwarepreservation.computerhistory.org/ALGOL/report/Algol60_report_CACM_1960_June.pdf).
-}

module Control.Lens.Grammar.BackusNaur
  ( -- * BackusNaurForm
    BackusNaurForm (..)
  , Bnf (..)
  , liftBnf0
  , liftBnf1
  , liftBnf2
  , diffB
  ) where

import Control.Lens
import Control.Lens.Grammar.RegEx
import Control.Lens.Grammar.Token
import Control.Lens.Grammar.Symbol
import Control.Lens.Grammar.Try
import Data.Bifunctor.Joker
import Data.Coerce
import Data.Function
import Data.List (stripPrefix)
import qualified Data.Map.Strict as Map
import Data.Map.Strict (Map)
import Data.MemoTrie (HasTrie, memo, memo2)
import Data.Monoid.Disjunctive
import qualified Data.Set as Set
import Data.Set (Set)
import Text.ParserCombinators.ReadP (ReadP)

{- | `BackusNaurForm` grammar combinators formalize traced
`rule` abstraction and general recursion with `ruleRec`,
related by this invariant.

> prop> rule label bnf = ruleRec label (\_ -> bnf)

The `BackusNaurForm` interface is reminiscent of
two distinct notions of "trace".
First as a [traced Cartesian monoidal category]
(https://ncatlab.org/nlab/show/traced+monoidal+category#in_cartesian_monoidal_categories)
which models general recursion abstractly,
and second as a `Debug.Trace.trace`-like label for `rule` abstraction.
The category @(->)@ already has a traced @(,)@-monoidal structure
in the form of `Data.Profunctor.unfirst` @=@ `Control.Arrow.loop`
or equivalently the fixpoint function `fix`,
determining default methods for a `BackusNaurForm`.

> prop> rule _ = id
> prop> ruleRec _ = fix

The `BackusNaurForm` interface permits overloading these methods,
and tracing them with a label.
When @m a@ is a `BackusNaurForm` for a `MonadFail`
& `Control.Applicative.Alternative` @m@,
`fail` should trace its message with a `rule` label.

> prop> fail label = rule label empty

Both context-free `Control.Lens.Grammar.Grammatical`
& `Control.Lens.Grammar.CtxGrammatical` grammars
support the `BackusNaurForm` interface.
See Breitner, [Showcasing Applicative]
(https://www.joachim-breitner.de/blog/710-Showcasing_Applicative),
for the original interface.

-}
class BackusNaurForm bnf where

  {- | Rule abstraction. -}
  rule :: String -> bnf -> bnf
  rule _ = id

  {- | General recursion. -}
  ruleRec :: String -> (bnf -> bnf) -> bnf
  ruleRec _ = fix

{- | A t'Bnf' consists of a distinguished starting rule
and a map of rules by their names, which can be of any `Ord`ered type.
When a t'Bnf' of `String` names supports `NonTerminalSymbol`s,
then it supports the `BackusNaurForm` interface
by replacing recursive calls with `nonTerminal`s.

> prop> ruleRec label f = rule label (f (nonTerminal label))

-}
data Bnf name rule = Bnf
  { startBnf :: rule
  , rulesBnf :: Map name rule
  } deriving stock (Eq, Ord, Show, Read, Functor, Foldable, Traversable)

{- | Lift a rule to a t'Bnf'. -}
liftBnf0 :: a -> Bnf name a
liftBnf0 a = Bnf a Map.empty

{- | Lift a function of rules to t'Bnf's. -}
liftBnf1 :: Coercible a b => (a -> b) -> Bnf name a -> Bnf name b
liftBnf1 f (Bnf start rules) = Bnf (f start) (fmap coerce rules)

{- | Lift a binary function of rules to t'Bnf's. -}
liftBnf2
  :: (Ord name, Coercible a c, Coercible b c, DisjunctiveMonoid c)
  => (a -> b -> c) -> Bnf name a -> Bnf name b -> Bnf name c
liftBnf2 f (Bnf start0 rules0) (Bnf start1 rules1) =
  Bnf (f start0 start1)
    (Map.unionWith (>|<) (fmap coerce rules0) (fmap coerce rules1))

{- |
The [Brzozowski derivative]
(https://dl.acm.org/doi/pdf/10.1145/321239.321249) of a
`RegEx`tended t'Bnf', with memoization.

> prop> word =~ diffB prefix pattern = prefix <> word =~ pattern

Unfortunately, despite elegance & optimization, Brzozowski's
pattern matching algorithm is worst case exponential in grammar size.
See Might, Darais & Spiewak, [Parsing With Derivatives]
(https://matt.might.net/papers/might2011derivatives.pdf).
-}
diffB
  :: (Categorized token, HasTrie token, Show token)
  => [token]
  -> Bnf String (RegEx token String) -> Bnf String (RegEx token String)
diffB w (Bnf start rules) = Bnf l (Map.union rules (Map.fromList derived))
  where
    -- (matches? w L), short of its final (δ L)
    l = foldl' (flip d) start w
    -- (define/memoize (D c L))
    d = memo2 $ \c -> \case
      SeqEmpty -> falseP
      Class cls -> if tokenClass cls c then mempty else falseP
      Alternate l1 l2 ls -> anyP (d c) (l1 : l2 : ls)
      Sequence l1 l2' ls
        | δ l1 -> d c l2 >|< d c l1 <> l2
        | otherwise -> d c l1 <> l2
        where
          l2 = mconcat (l2' : ls)
      KleeneStar l1 -> d c l1 <> starK l1
      KleeneOpt l1 -> d c l1
      KleenePlus l1 -> d c l1 <> starK l1
      KleeneQuant lo hi l1 ->
        d c l1 <> quantK (max 0 (lo - 1)) (subtract 1 <$> hi) l1
      NonTerminal name -> nonTerminal (named c name)
    -- (define/fix (δ L) #:bottom #f)
    δ = memo $ \l1 ->
      let
        names = fixpoint
          (\ns -> Set.filter (nullable ns . ruleOf) (reach l1))
          Set.empty
      in nullable names l1
    -- names stand for nodes, a derivative's for (D c L) of its L
    named c name = "∂" <> show c <> " " <> name
    ruleOf name = Map.findWithDefault derivative name rules
      where
        derivative = anyP (uncurry d)
          [ (c, ruleOf name')
          | c <- cs, Just name' <- [stripPrefix (named c "") name] ]
    cs = Set.toList (Set.fromList w)
    reach l1 = fixpoint
      (\names -> names <> foldMap (nonTerminals . ruleOf) names)
      (nonTerminals l1)
    derived =
      [ (name, ruleOf name)
      | name <- Set.toList (reach l)
      , Map.notMember name rules ]

-- (δ L), given the names of rules which are nullable.
nullable :: Set String -> RegEx token String -> Bool
nullable names = \case
  SeqEmpty -> True
  Alternate l1 l2 ls -> any (nullable names) (l1 : l2 : ls)
  Class _ -> False
  KleeneStar _ -> True
  Sequence l1 l2 ls -> all (nullable names) (l1 : l2 : ls)
  KleeneOpt _ -> True
  KleenePlus l1 -> nullable names l1
  KleeneQuant lo hi l1
    | maybe False (max 0 lo >) hi -> False
    | otherwise -> lo <= 0 || nullable names l1
  NonTerminal name -> Set.member name names

nonTerminals :: RegEx token String -> Set String
nonTerminals = foldMap Set.singleton

-- The least fixpoint of a monotone function above a value.
fixpoint :: Eq a => (a -> a) -> a -> a
fixpoint f a = let a' = f a in if a' == a then a else fixpoint f a'

-- instances
instance (name ~ String, DisjunctiveMonoid rule, NonTerminalSymbol rule)
  => BackusNaurForm (Bnf name rule) where
    rule label (Bnf newRule oldRules) = (nonTerminal label)
      {rulesBnf = Map.insertWith (>|<) label newRule oldRules}
    ruleRec label f = rule label (f (nonTerminal label))
instance (forall x. BackusNaurForm (f x))
  => BackusNaurForm (Joker f a b) where
    rule name = Joker . rule name . runJoker
    ruleRec name = Joker . ruleRec name . dimap Joker runJoker
instance BackusNaurForm (ReadP a)
instance TerminalSymbol token rule
  => TerminalSymbol token (Bnf name rule) where
  terminal = liftBnf0 . terminal
instance NonTerminalSymbol rule
  => NonTerminalSymbol (Bnf name rule) where
  nonTerminal = liftBnf0 . nonTerminal
instance Tried rule => Tried (Bnf name rule) where
  try = liftBnf1 try
instance Tokenized token rule
  => Tokenized token (Bnf name rule) where
  anyToken = liftBnf0 anyToken
  token = liftBnf0 . token
  oneOf = liftBnf0 . oneOf
  notOneOf = liftBnf0 . notOneOf
  asIn = liftBnf0 . asIn
  notAsIn = liftBnf0 . notAsIn
  tokenClass = liftBnf0 . tokenClass
instance (Ord name, KleeneStarAlgebra rule)
  => KleeneStarAlgebra (Bnf name rule) where
  starK = liftBnf1 starK
  plusK = liftBnf1 plusK
  optK = liftBnf1 optK
  quantK lo hi = liftBnf1 (quantK lo hi)
instance (Ord name, DisjunctiveMonoid rule)
  => DisjunctiveMonoid (Bnf name rule) where
  falseP = liftBnf0 falseP
  (>|<) = liftBnf2 (>|<)
instance (Ord name, DisjunctiveMonoid rule, Monoid rule)
  => Monoid (Bnf name rule) where
  mempty = liftBnf0 mempty
instance (Ord name, DisjunctiveMonoid rule, Semigroup rule)
  => Semigroup (Bnf name rule) where
  (<>) = liftBnf2 (<>)
