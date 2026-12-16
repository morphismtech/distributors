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
    BackusNaurForm (..), failBnf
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
import Data.Bifunctor.Joker
import Data.Coerce
import Data.Function
import Data.List (stripPrefix)
import qualified Data.Map as Map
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

Both context-free `Control.Lens.Grammar.Grammar`s
& `Control.Lens.Grammar.CtxGrammar`s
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

-- | A nonterminal symbol to indicate a failure.
failBnf :: (BackusNaurForm bnf, DisjunctiveMonoid bnf) => String -> bnf
failBnf msg = rule msg falseP

{- | A t'Bnf' consists of a distinguished starting rule
and a set of named rules. When a t'Bnf' supports `NonTerminalSymbol`s,
then it supports the `BackusNaurForm` interface
by replacing recursive calls with `nonTerminal`s.

> prop> ruleRec label f = rule label (f (nonTerminal label))

-}
data Bnf rule = Bnf
  { startBnf :: rule
  , rulesBnf :: Set (String, rule)
  } deriving stock (Eq, Ord, Show, Read)

{- | Lift a rule to a t'Bnf'. -}
liftBnf0 :: Ord a => a -> Bnf a
liftBnf0 a = Bnf a mempty

{- | Lift a function of rules to t'Bnf's. -}
liftBnf1 :: (Coercible a b, Ord b) => (a -> b) -> Bnf a -> Bnf b
liftBnf1 f (Bnf start rules) = Bnf (f start) (Set.map coerce rules)

{- | Lift a binary function of rules to t'Bnf's. -}
liftBnf2
  :: (Coercible a c, Coercible b c, Ord c)
  => (a -> b -> c) -> Bnf a -> Bnf b -> Bnf c
liftBnf2 f (Bnf start0 rules0) (Bnf start1 rules1) =
  Bnf (f start0 start1) (Set.map coerce rules0 <> Set.map coerce rules1)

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
  => [token] -> Bnf (RegEx token) -> Bnf (RegEx token)
diffB w (Bnf start rules) = Bnf l (rules <> Set.fromList derived)
  where
    -- (matches? w L), short of its final (δ L)
    l = foldl' (flip d) start w
    -- (define/memoize (D c L))
    d = memo2 $ \c -> \case
      SeqEmpty -> falseP
      RegExam (OneOf as) -> if c `elem` as then mempty else falseP
      RegExam (NotOneOf as (AndAsIn category)) ->
        if elem c as || categorize c /= category then falseP else mempty
      RegExam (NotOneOf as (AndNotAsIn categories)) ->
        if elem c as || elem (categorize c) categories then falseP else mempty
      RegExam (Alternate l1 l2 ls) -> anyP (d c) (l1 : l2 : ls)
      Sequence l1 l2' ls
        | δ l1 -> d c l2 >|< d c l1 <> l2
        | otherwise -> d c l1 <> l2
        where
          l2 = mconcat (l2' : ls)
      KleeneStar l1 -> d c l1 <> starK l1
      KleeneOpt l1 -> d c l1
      KleenePlus l1 -> d c l1 <> starK l1
      NonTerminal name -> nonTerminal (named c name)
    -- (define/fix (δ L) #:bottom #f)
    δ = memo $ \l1 ->
      let
        names = fixpoint
          (\ns -> Set.filter (any (nullable ns) . ruleOf) (reach l1))
          Set.empty
      in nullable names l1
    -- names stand for nodes, a derivative's for (D c L) of its L
    named c name = "∂" <> show c <> " " <> name
    ruleOf name = Map.findWithDefault derivative name bodies
      where
        derivative = concat
          [ d c <$> ruleOf name'
          | c <- cs, Just name' <- [stripPrefix (named c "") name] ]
    bodies = Map.fromListWith (flip (<>))
      [(name, [l1]) | (name, l1) <- Set.toList rules]
    cs = Set.toList (Set.fromList w)
    reach l1 = fixpoint
      (\names -> names <> foldMap (foldMap nonTerminals . ruleOf) names)
      (nonTerminals l1)
    derived =
      [ (name, l1)
      | name <- Set.toList (reach l)
      , Map.notMember name bodies
      , l1 <- ruleOf name ]

-- (δ L), given the names of rules which are nullable.
nullable :: Set String -> RegEx token -> Bool
nullable names = \case
  SeqEmpty -> True
  RegExam (Alternate l1 l2 ls) -> any (nullable names) (l1 : l2 : ls)
  RegExam _ -> False
  KleeneStar _ -> True
  Sequence l1 l2 ls -> all (nullable names) (l1 : l2 : ls)
  KleeneOpt _ -> True
  KleenePlus l1 -> nullable names l1
  NonTerminal name -> Set.member name names

nonTerminals :: RegEx token -> Set String
nonTerminals = \case
  NonTerminal name -> Set.singleton name
  Sequence l1 l2 ls -> foldMap nonTerminals (l1 : l2 : ls)
  KleeneStar l1 -> nonTerminals l1
  KleeneOpt l1 -> nonTerminals l1
  KleenePlus l1 -> nonTerminals l1
  RegExam (Alternate l1 l2 ls) -> foldMap nonTerminals (l1 : l2 : ls)
  _ -> Set.empty

-- The least fixpoint of a monotone function above a value.
fixpoint :: Eq a => (a -> a) -> a -> a
fixpoint f a = let a' = f a in if a' == a then a else fixpoint f a'

-- instances
instance (Ord rule, NonTerminalSymbol rule)
  => BackusNaurForm (Bnf rule) where
    rule label (Bnf newRule oldRules) = (nonTerminal label)
      {rulesBnf = Set.insert (label, newRule) oldRules}
    ruleRec label f = rule label (f (nonTerminal label))
instance (forall x. BackusNaurForm (f x))
  => BackusNaurForm (Joker f a b) where
    rule name = Joker . rule name . runJoker
    ruleRec name = Joker . ruleRec name . dimap Joker runJoker
instance BackusNaurForm (ReadP a)
instance (Ord rule, TerminalSymbol token rule)
  => TerminalSymbol token (Bnf rule) where
  terminal = liftBnf0 . terminal
instance (Ord rule, NonTerminalSymbol rule)
  => NonTerminalSymbol (Bnf rule) where
  nonTerminal = liftBnf0 . nonTerminal
instance (Ord rule, Tokenized token rule)
  => Tokenized token (Bnf rule) where
  anyToken = liftBnf0 anyToken
  token = liftBnf0 . token
  oneOf = liftBnf0 . oneOf
  notOneOf = liftBnf0 . notOneOf
  asIn = liftBnf0 . asIn
  notAsIn = liftBnf0 . notAsIn
instance (Ord rule, TokenAlgebra token rule)
  => TokenAlgebra token (Bnf rule) where
  tokenClass = liftBnf0 . tokenClass
instance (Ord rule, KleeneStarAlgebra rule)
  => KleeneStarAlgebra (Bnf rule) where
  starK = liftBnf1 starK
  plusK = liftBnf1 plusK
  optK = liftBnf1 optK
instance (Ord rule, DisjunctiveMonoid rule)
  => DisjunctiveMonoid (Bnf rule) where
  falseP = liftBnf0 falseP
  (>|<) = liftBnf2 (>|<)
instance (Ord rule, Monoid rule) => Monoid (Bnf rule) where
  mempty = liftBnf0 mempty
instance (Ord rule, Semigroup rule) => Semigroup (Bnf rule) where
  (<>) = liftBnf2 (<>)
