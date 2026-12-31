{- |
Module      : Control.Lens.Grammar.BackusNaur
Description : Backus-Naur forms, lookahead & pattern matching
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
  , diffB
    -- * NotFollowed
  , NotFollowed (..)
  , munch
  , munch1
  , skipMunch
  , skipSpaces
    -- * Tried
  , Tried (..)
  ) where

import Control.Lens
import Control.Lens.Grammar.RegEx
import Control.Lens.Grammar.Token
import Control.Lens.Grammar.Symbol
import Control.Monad (ap, guard)
import Data.Bifunctor.Joker
import Data.Function
import Data.List (stripPrefix)
import qualified Data.Map.Strict as Map
import Data.Map.Strict (Map)
import Data.MemoTrie (HasTrie, memo, memo2)
import Data.Monoid.Disjunctive
import Data.Profunctor.Distributor
  (Alternator (..), Distributor (..), skipManyP)
import Data.Profunctor.Monoidal ((*<))
import qualified Data.Set as Set
import Data.Set (Set)
import Data.Void (Void, absurd, vacuous)
import Text.ParserCombinators.ReadP (ReadP)
import qualified Text.ParserCombinators.ReadP as ReadP

-- $setup
-- >>> import Control.Lens.Grammar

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

{- | A t'Bnf' consists of a distinguished start, usually a starting rule,
and a map of rules by their names, which can be of any `Ord`ered type.
When a t'Bnf' of `String` names supports `NonTerminalSymbol`s,
then it supports the `BackusNaurForm` interface
by replacing recursive calls with `nonTerminal`s.

> prop> ruleRec label f = rule label (f (nonTerminal label))

Like a writer, @Bnf name rule@ is a `Monad` of its start
which accumulates rules, alternating those of the same name.
Its lexical & algebraic combinators lift those of its start.

>>> putStringLn (Sarati (rule "ab" (token 'a' >|< token 'b') <> token 'c'))
\q{ab}c
{ab} = [ab]
-}
data Bnf name rule a = Bnf
  { startBnf :: a
  , rulesBnf :: Map name rule
  } deriving stock (Eq, Ord, Show, Read, Functor, Foldable, Traversable)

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
  -> Bnf String (RegEx token String) (RegEx token String)
  -> Bnf String (RegEx token String) (RegEx token String)
diffB w (Bnf start rules) = Bnf l (Map.union rules (Map.fromList derived))
  where
    -- (matches? w L), short of its final (δ L)
    l = foldl' (flip d) start w
    -- (define/memoize (D c L))
    d = memo2 $
      diffStep d (\c l1 -> applyGuard c (δ l1)) (\c -> nonTerminal . named c)
    -- (define/fix (δ L) #:bottom ∅): lookahead-guard nullability in DNF.
    δ = memo $ \l1 ->
      let
        reachable = Set.toList (reach l1)
        guards = fixpoint
          (\gs -> Map.fromList [(n, nullGuard gs (ruleOf n)) | n <- reachable])
          Map.empty
      in nullGuard guards l1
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

{- | Negative lookahead: succeeds without consuming input when the
remaining stream does not begin with a prefix matching the given
nonterminal-free regular expression.

Supported by static grammars (`RegEx`, t'Bnf',
`Control.Lens.Grammar.SaratiReg`, `Control.Lens.Grammar.Sarati`,
`Data.Profunctor.Grammar.Grammor`), predicates on token lists, `ReadP`, and
`Data.Profunctor.Grammar.Parsector.Parsector` (in both parse and print
modes, recording deferred checks verified by
`Data.Profunctor.Grammar.Parsector.unparsecP`).

Note: when writing a polymorphic grammar that sequences `notFollowedBy`
with `Data.Profunctor.Monoidal.>*` or `Data.Profunctor.Monoidal.*<`,
constrain @p@ with
@forall x y. (x ~ (), y ~ ()) => NotFollowed token (p x y)@,
matching how `Control.Lens.Grammar.Lexical` constrains
`Control.Lens.Grammar.Symbol.TerminalSymbol`.

In `Data.Profunctor.Grammar.Parsector.Parsector` print mode,
`Control.Applicative.<|>` does
not backtrack when a lookahead is violated by tokens emitted later, and raw
`Data.Profunctor.Grammar.Parsector.runParsector` callers must verify
`Data.Profunctor.Grammar.Parsector.parsecChecks` themselves.
-}
class Categorized token => NotFollowed token p | p -> token where
  {- | Negative lookahead: succeeds without consuming input when no prefix
  of the remaining stream matches the given regular expression.
  -}
  notFollowedBy :: RegEx token Void -> p

  {- | Positive lookahead: succeeds without consuming input when some prefix
  of the remaining stream matches the given regular expression.

  > prop> followedBy = notFollowedBy . notFollowedBy
  -}
  followedBy :: RegEx token Void -> p
  followedBy = notFollowedBy . notFollowedBy

  {- | End of input: succeeds without consuming input when no token remains.
  Like `anyToken`, pass a type application (e.g. @eof \@Char@) when @p@ is
  polymorphic.

  > prop> eof = notFollowedBy anyToken
  -}
  eof :: p
  eof = notFollowedBy anyToken

{- | Maximal sequence of zero or more tokens in a t'TokenClass',
like `Text.ParserCombinators.ReadP.munch`: parses and prints tokens in
the class until the next token is not in the class.

> prop> munch cls = manyP (tokenClass cls) *< notFollowedBy (tokenClass cls)
-}
munch
  :: forall p a.
     (Distributor p, Tokenized a (p a a), NotFollowed a (p () ()))
  => TokenClass a -> p [a] [a]
munch cls =
  manyP (tokenClass cls) *< (notFollowedBy (tokenClass cls) :: p () ())

{- | Maximal sequence of one or more tokens in a t'TokenClass',
like `Text.ParserCombinators.ReadP.munch1`: parses and prints at least
one token in the class until the next token is not in the class.

> prop> munch1 cls = someP (tokenClass cls) *< notFollowedBy (tokenClass cls)
-}
munch1
  :: forall p a.
     (Alternator p, Tokenized a (p a a), NotFollowed a (p () ()))
  => TokenClass a -> p [a] [a]
munch1 cls =
  someP (tokenClass cls) *< (notFollowedBy (tokenClass cls) :: p () ())

{- | Skip a maximal sequence of zero or more tokens in a t'TokenClass'
on parse; emits nothing on print and asserts the following token is not
in the class.

> prop> skipMunch c = skipManyP (tokenClass c) *< notFollowedBy (tokenClass c)
-}
skipMunch
  :: forall p a.
     (Distributor p, Tokenized a (p a a), NotFollowed a (p () ()))
  => TokenClass a -> p () ()
skipMunch cls =
  skipManyP (tokenClass cls :: p a a)
    *< (notFollowedBy (tokenClass cls) :: p () ())

{- | Skip a maximal sequence of whitespace characters (matching
`Data.Char.isSpace`), like `Text.ParserCombinators.ReadP.skipSpaces`:
parses all following whitespace, prints nothing, and asserts the
following character is not whitespace.
-}
skipSpaces
  :: (Distributor p, Tokenized Char (p Char Char), NotFollowed Char (p () ()))
  => p () ()
skipSpaces = skipMunch (oneOf "\t\n\v\f\r" >|< asIn Space)

{- | `Tried` provides `try` for backtracking on failure
in predictive parsers such as
t'Data.Profunctor.Grammar.Parsector.Parsector'.

For non-predictive backends and static grammars, `try` is `id` by default.

`try` should be idempotent.

> prop> try . try = try
-}
class Tried p where
  try :: p -> p
  try = id

-- | DNF lookahead guard: a disjunction of conjunctions of forbidden prefixes.
-- The empty outer set is False; the empty inner set is True.
type Guard token = Set (Set (RegEx token Void))

guardFalse :: Guard token
guardFalse = Set.empty

guardTrue :: Guard token
guardTrue = Set.singleton Set.empty

guardNot :: RegEx token Void -> Guard token
guardNot r = Set.singleton (Set.singleton r)

guardOr :: Categorized token => Guard token -> Guard token -> Guard token
guardOr g1 g2 = minimizeGuard (Set.union g1 g2)

guardAnd :: Categorized token => Guard token -> Guard token -> Guard token
guardAnd g1 g2
  | Set.null g1 || Set.null g2 = guardFalse
  | otherwise = minimizeGuard $ Set.fromList
      [Set.union c1 c2 | c1 <- Set.toList g1, c2 <- Set.toList g2]

-- | Drop clauses subsumed by a weaker (subset) clause.
minimizeGuard :: Categorized token => Guard token -> Guard token
minimizeGuard g
  | Set.member Set.empty g = guardTrue
  | otherwise = Set.filter
      (\c -> not (any (\c' -> c' /= c && Set.isSubsetOf c' c) cs))
      g
  where
    cs = Set.toList g

-- | Lookahead-guard nullability given a rule lookup.
nullGuardWith
  :: Categorized token
  => (rule -> Guard token) -> RegEx token rule -> Guard token
nullGuardWith onRule = go
  where
    go = \case
      SeqEmpty -> guardTrue
      Class _ -> guardFalse
      NotFollowedBy r -> guardNot r
      Alternate l1 l2 ls -> foldr (guardOr . go) guardFalse (l1 : l2 : ls)
      Sequence l1 l2 ls -> foldr (guardAnd . go) guardTrue (l1 : l2 : ls)
      KleeneStar _ -> guardTrue
      KleeneOpt _ -> guardTrue
      KleenePlus l1 -> go l1
      KleeneQuant lo hi l1
        | maybe False (max 0 lo >) hi -> guardFalse
        | lo <= 0 -> guardTrue
        | otherwise -> go l1
      NonTerminal name -> onRule name

-- | Lookahead-guard nullability of a CFG expression given rule guards.
nullGuard
  :: Categorized token
  => Map String (Guard token) -> RegEx token String -> Guard token
nullGuard guards = nullGuardWith (\n -> Map.findWithDefault guardFalse n guards)

-- | Lookahead-guard nullability of a nonterminal-free regular expression.
nullGuardVoid :: Categorized token => RegEx token Void -> Guard token
nullGuardVoid = nullGuardWith absurd

-- | Apply a lookahead guard stepped by @c@ in front of @rest@.
applyGuard
  :: Categorized token
  => token -> Guard token -> RegEx token String -> RegEx token String
applyGuard c g rest
  | Set.null g = falseP
  | Set.member Set.empty g = rest
  | otherwise = vacuous (stepGuard c g) <> rest

-- | Step a DNF lookahead guard by token @c@.
stepGuard :: Categorized token => token -> Guard token -> RegEx token Void
stepGuard c g = anyP stepClause (Set.toList g)
  where
    stepClause rs
      | Set.null rs = mempty
      | otherwise =
          let r = anyP id (Set.toList rs)
          in notFollowedBy (stepGuard c (nullGuardVoid r) >|< dVoid c r)

-- | Single-token derivative step, parameterized over recursion, guards,
-- and nonterminal handling.
diffStep
  :: (Categorized token, Eq rule)
  => (token -> RegEx token rule -> RegEx token rule)
  -> (token -> RegEx token rule -> RegEx token rule -> RegEx token rule)
  -> (token -> rule -> RegEx token rule)
  -> token
  -> RegEx token rule
  -> RegEx token rule
diffStep step onGuard onRule c = \case
  SeqEmpty -> falseP
  Class cls -> if tokenClass cls c then mempty else falseP
  NotFollowedBy _ -> falseP
  Alternate l1 l2 ls -> anyP (step c) (l1 : l2 : ls)
  Sequence l1 l2' ls ->
    let l2 = mconcat (l2' : ls)
    in onGuard c l1 (step c l2) >|< step c l1 <> l2
  KleeneStar l1 -> step c l1 <> starK l1
  KleeneOpt l1 -> step c l1
  KleenePlus l1 -> step c l1 <> starK l1
  KleeneQuant lo hi l1
    | lo < 0 -> step c (quantK 0 hi l1)
    | maybe False (lo >) hi -> falseP
    | hi == Just 0 -> falseP
    | lo <= 1, Nothing <- hi -> step c l1 <> starK l1
    | otherwise ->
        let rest = quantK (max 0 (lo - 1)) (subtract 1 <$> hi) l1
        in onGuard c l1 (step c rest) >|< step c l1 <> rest
  NonTerminal name -> onRule c name

-- | Single-token derivative of a nonterminal-free regular expression.
dVoid :: Categorized token => token -> RegEx token Void -> RegEx token Void
dVoid = diffStep
  dVoid
  (\c l1 rest -> stepGuard c (nullGuardVoid l1) <> rest)
  (const absurd)

nonTerminals :: RegEx token String -> Set String
nonTerminals = foldMap Set.singleton

-- The least fixpoint of a monotone function above a value.
fixpoint :: Eq a => (a -> a) -> a -> a
fixpoint f a = let a' = f a in if a' == a then a else fixpoint f a'

-- instances
instance (Ord name, DisjunctiveMonoid rule)
  => Applicative (Bnf name rule) where
    pure start = Bnf start Map.empty
    (<*>) = ap
instance (Ord name, DisjunctiveMonoid rule) => Monad (Bnf name rule) where
  Bnf start rules >>= f = case f start of
    Bnf start' rules' -> Bnf start' (Map.unionWith (>|<) rules rules')
instance
  (name ~ String, a ~ rule, DisjunctiveMonoid rule, NonTerminalSymbol rule)
  => BackusNaurForm (Bnf name rule a) where
    rule label (Bnf newRule oldRules) =
      Bnf (nonTerminal label) (Map.insertWith (>|<) label newRule oldRules)
    ruleRec label f = rule label (f (nonTerminal label))
instance (forall x. BackusNaurForm (f x))
  => BackusNaurForm (Joker f a b) where
    rule name = Joker . rule name . runJoker
    ruleRec name = Joker . ruleRec name . dimap Joker runJoker
instance BackusNaurForm (ReadP a)
instance (Ord name, DisjunctiveMonoid rule, TerminalSymbol token a)
  => TerminalSymbol token (Bnf name rule a) where
  terminal = pure . terminal
instance (Ord name, DisjunctiveMonoid rule, NonTerminalSymbol a)
  => NonTerminalSymbol (Bnf name rule a) where
  nonTerminal = pure . nonTerminal
instance (Ord name, DisjunctiveMonoid rule, Tokenized token a)
  => Tokenized token (Bnf name rule a) where
  tokenClass = pure . tokenClass
instance (Ord name, DisjunctiveMonoid rule, KleeneStarAlgebra a)
  => KleeneStarAlgebra (Bnf name rule a) where
  starK = fmap starK
  plusK = fmap plusK
  optK = fmap optK
  quantK lo hi = fmap (quantK lo hi)
instance (Ord name, DisjunctiveMonoid rule, DisjunctiveMonoid a)
  => DisjunctiveMonoid (Bnf name rule a) where
  falseP = pure falseP
  (>|<) = liftA2 (>|<)
instance (Ord name, DisjunctiveMonoid rule, Monoid a)
  => Monoid (Bnf name rule a) where
  mempty = pure mempty
instance (Ord name, DisjunctiveMonoid rule, Semigroup a)
  => Semigroup (Bnf name rule a) where
  (<>) = liftA2 (<>)
{- | Lookaheads normalize:
@(?![])@ to `mempty`, @(?!(?=r))@ to @(?!r)@,
@(?!(?=r)|s)@ to @(?!r|s)@, since some prefix matches @(?=r)@
just when some prefix matches @r@,
& any whose argument unconditionally matches the empty word to `falseP`.
-}
instance Categorized token => NotFollowed token (RegEx token rule) where
  notFollowedBy = \case
    rex | rex == falseP -> SeqEmpty
    NotFollowedBy (NotFollowedBy rex) -> notFollowedBy rex
    Alternate rex0 rex1 rexes
      | any isFollowedBy alternatives ->
          notFollowedBy (anyP unwrap alternatives)
      where
        alternatives = rex0 : rex1 : rexes
        isFollowedBy = \case
          NotFollowedBy (NotFollowedBy _) -> True
          _ -> False
        unwrap = \case
          NotFollowedBy (NotFollowedBy rex) -> rex
          rex -> rex
    rex
      | nullGuardVoid rex == guardTrue -> Class falseP
      | otherwise -> NotFollowedBy rex
{- | A list of tokens is `followedBy` a regular expression
when some prefix of it matches, in the context of the rest,
as Brzozowski derivatives find.

>>> notFollowedBy (terminal "ab") "abc" :: Bool
False
>>> followedBy (terminal "ab" <> notFollowedBy (token 'c')) "abc" :: Bool
False
>>> eof "" :: Bool
True
-}
instance Categorized token => NotFollowed token ([token] -> Bool) where
  notFollowedBy rex = not . followedBy rex
  -- a class matches only a prefix of one token
  followedBy (Class cls) word = case word of
    tok : _ -> tokenClass cls tok
    [] -> False
  followedBy rex word = guarded (nullGuardVoid rex) || case word of
    tok : rest | rex' <- dVoid tok rex, rex' /= falseP -> followedBy rex' rest
    _ -> False
    where
      guarded = any (all (\forbidden -> notFollowedBy forbidden word))
  eof = null
instance (Ord name, DisjunctiveMonoid rule, NotFollowed token a)
  => NotFollowed token (Bnf name rule a) where
  notFollowedBy = pure . notFollowedBy
  followedBy = pure . followedBy
  eof = pure eof
instance
  (a ~ (), b ~ (), Categorized token, NotFollowed token (f ()))
  => NotFollowed token (Joker f a b) where
    notFollowedBy = Joker . notFollowedBy @token
    followedBy = Joker . followedBy @token
    eof = Joker (eof @token)
instance a ~ () => NotFollowed Char (ReadP a) where
  notFollowedBy rex = ReadP.look >>= guard . notFollowedBy rex
  followedBy rex = ReadP.look >>= guard . followedBy rex
  eof = ReadP.eof
instance Tried (RegEx token rule)
instance Tried a => Tried (Bnf name rule a) where
  try = fmap try
instance Tried (f b) => Tried (Joker f a b) where
  try = Joker . try . runJoker
instance Tried (ReadP a)
