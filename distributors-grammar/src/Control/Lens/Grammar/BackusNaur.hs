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
    -- * LL(1)
  , ll1Conflicts
  , LL1Conflict (..)
  , LL1ConflictSort (..)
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
import Data.Bifoldable (Bifoldable (bifoldMap))
import Data.Bifunctor.Joker
import Data.Bitraversable (Bitraversable (bitraverse))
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
data Bnf k a b = Bnf
  { startBnf :: b
  , rulesBnf :: Map k a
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

{- | The conflicts which keep a `RegEx`tended t'Bnf' from being @LL(1)@,
that is, from being parsed predictively by one token of lookahead,
committing to an alternative by its first token, as
t'Data.Profunctor.Grammar.Parsector.Parsector' does.
An empty list means the grammar is @LL(1)@.

Alternatives are tried in order, so besides the usual conditions,
that alternatives start with distinct tokens & that repetitions
& options start with tokens which can't follow them,
a nullable alternative mustn't precede one which can consume tokens
on the same lookahead, since it would succeed first without consuming.
Left recursion is reported too, since a predictive parser diverges on it.

Token classes are compared by their intersections, `>&<`, and
1-token lookaheads (`NotFollowedBy` of token classes, their
alternations, and positive lookaheads, including `eof` and `munch`)
narrow the 1-token lookahead sets accordingly.

This inspects the normalized `RegEx`tended t'Bnf', so conflicts
eliminated by `RegEx` normalization inside an un-ruled regular
subexpression (such as @a*a@ normalizing to @a+@, or @a?|b@ to @[ab]?@)
are not reported unless separated by a `rule`.
-}
ll1Conflicts
  :: Categorized token
  => Bnf String (RegEx token String) (RegEx token String)
  -> [LL1Conflict token]
ll1Conflicts (Bnf start rules) =
  [ LL1Conflict (Just name) LL1LeftRecursion falseP (NonTerminal name)
  | name <- Map.keys rules, leftRecursive name
  ]
  <> check Nothing start (True, falseP)
  <> concat
    [ check (Just name) body (Map.findWithDefault falseP name follows)
    | (name, body) <- Map.toList rules
    ]
  where
    -- least fixpoints of 1-token nullability & first tokens of rules
    (nulls, firsts) = fixpoint
      (\(ns, fs) -> (fmap (null1 ns) rules, fmap (first1 ns fs) rules))
      (falseP <$ rules, falseP <$ rules)
    nullsOf = null1 nulls
    firstsOf = first1 nulls firsts

    -- least fixpoint of the 1-token lookahead which may follow each rule
    follows = fixpoint
      (\fs -> Map.unionsWith (>|<) $
        followed (True, falseP) start
        : [ followed (Map.findWithDefault falseP name fs) body
          | (name, body) <- Map.toList rules ])
      (falseP <$ rules)

    followed f = \case
      Sequence x y zs -> Map.unionsWith (>|<)
        [followed g item | (item, g) <- withFollows f (x : y : zs)]
      NonTerminal name -> Map.singleton name f
      KleeneStar a -> followed (again f a) a
      KleenePlus a -> followed (again f a) a
      KleeneOpt a -> followed f a
      KleeneQuant lo hi a
        | maybe False (max 0 lo >) hi || hi == Just 0 -> Map.empty
        | hi == Just 1 -> followed f a
        | otherwise -> followed (again f a) a
      Alternate x y zs ->
        Map.unionsWith (>|<) (map (followed f) (x : y : zs))
      _ -> Map.empty

    again f a = (False, firstsOf a) >|< f

    -- each item of a sequence, with the lookahead which may follow it
    withFollows f = snd . foldr step (f, [])
      where
        step item (g, acc) = (after item g, (item, g) : acc)
    after item f = (False, firstsOf item) >|< (nullsOf item >&< f)

    check name rex f = case rex of
      Sequence x y zs -> concat
        [check name item g | (item, g) <- withFollows f (x : y : zs)]
      KleeneStar a -> repetition a <> check name a (again f a)
      KleenePlus a -> repetition a <> check name a (again f a)
      KleeneOpt a -> repetition a <> check name a f
      KleeneQuant lo hi a
        | maybe False (max 0 lo >) hi || hi == Just 0 -> []
        | let lo' = max 0 lo, hi == Just lo' ->
            if lo' == 1 then check name a f else check name a (again f a)
        | Nothing <- hi -> repetition a <> check name a (again f a)
        | Just hi' <- hi ->
            repetition a <> check name a (if hi' >= 2 then again f a else f)
      Alternate x y zs ->
        concat [alternation a b | (a, bs) <- pairs (x : y : zs), b <- bs]
        <> concatMap (\a -> check name a f) (x : y : zs)
      _ -> []
      where
        conflict sort toks = LL1Conflict name sort toks rex
        repetition a =
          [ conflict LL1NullableRepetition (snd (nullsOf a))
          | nullsOf a /= falseP ]
          <> [ conflict LL1FirstFollow overlap
             | let overlap = firstsOf a >&< snd f
             , overlap /= falseP ]
        -- an alternative, & one after it
        alternation a b =
          [ conflict LL1FirstFirst overlap
          | let overlap = firstsOf a >&< firstsOf b
          , overlap /= falseP ]
          <> [ conflict LL1NullableAlternatives (snd common)
             | let common = nullsOf a >&< nullsOf b
             , common /= falseP ]
          <> [ conflict LL1NullableFirst shadow
             | let shadow = snd (nullsOf a) >&< firstsOf b
             , shadow /= falseP ]
          <> [ conflict LL1FirstFollow overlap
             | let overlap = firstsOf a >&< snd (nullsOf b >&< f)
             , overlap /= falseP ]
        pairs = \case
          [] -> []
          a : bs -> (a, bs) : pairs bs

    -- rules which can call themselves before consuming a token
    leftRecursive name = name `Set.member` reach Set.empty (leftCalls name)
    reach seen = \case
      [] -> seen
      next : rest
        | next `Set.member` seen -> reach seen rest
        | otherwise -> reach (Set.insert next seen) (leftCalls next <> rest)
    leftCalls name = maybe [] lefts (Map.lookup name rules)
    lefts = \case
      Sequence x y zs -> leftsOfSequence trueP (x : y : zs)
      NonTerminal name -> [name]
      KleeneStar a -> lefts a
      KleenePlus a -> lefts a
      KleeneOpt a -> lefts a
      KleeneQuant lo hi a
        | maybe False (max 0 lo >) hi || hi == Just 0 -> []
        | otherwise -> lefts a
      Alternate x y zs -> concatMap lefts (x : y : zs)
      _ -> []
    leftsOfSequence p = \case
      [] -> []
      item : items ->
        let p' = p >&< nullsOf item
        in lefts item <> if p' /= falseP then leftsOfSequence p' items else []

-- | 1-token lookahead set: whether end-of-input is allowed, and which
-- next tokens are allowed.
type Lookahead1 token = (Bool, TokenClass token)

-- | 1-token lookahead on which a `RegEx` may match the empty word,
-- given a rule lookup.
null1With
  :: Categorized token
  => (rule -> Lookahead1 token)
  -> RegEx token rule
  -> Lookahead1 token
null1With onRule = go
  where
    go = \case
      SeqEmpty -> trueP
      Class _ -> falseP
      NotFollowedBy (Class cls) -> notP (False, cls)
      NotFollowedBy (Alternate x y zs) ->
        allP (null1With absurd . NotFollowedBy) (x : y : zs)
      NotFollowedBy (NotFollowedBy r) ->
        null1With absurd r >|< (False, first1With absurd absurd r)
      NotFollowedBy _ -> trueP
      Sequence x y zs -> allP go (x : y : zs)
      Alternate x y zs -> anyP go (x : y : zs)
      NonTerminal name -> onRule name
      KleeneStar _ -> trueP
      KleeneOpt _ -> trueP
      KleenePlus a -> go a
      KleeneQuant lo hi a
        | maybe False (max 0 lo >) hi -> falseP
        | lo <= 0 -> trueP
        | otherwise -> go a

-- | 1-token lookahead on which a CFG `RegEx` may match the empty word.
null1
  :: Categorized token
  => Map String (Lookahead1 token)
  -> RegEx token String
  -> Lookahead1 token
null1 ns = null1With (\name -> Map.findWithDefault falseP name ns)

-- | The first tokens of a `RegEx`, narrowed by any leading 1-token lookaheads,
-- given rule lookups.
first1With
  :: Categorized token
  => (rule -> Lookahead1 token)
  -> (rule -> TokenClass token)
  -> RegEx token rule
  -> TokenClass token
first1With onNull onFirst = go
  where
    go = \case
      SeqEmpty -> falseP
      Class cls -> cls
      NotFollowedBy _ -> falseP
      Sequence x y zs -> firstOfSequence (x : y : zs)
      Alternate x y zs -> anyP go (x : y : zs)
      NonTerminal name -> onFirst name
      KleeneStar a -> go a
      KleeneOpt a -> go a
      KleenePlus a -> go a
      KleeneQuant lo hi a
        | maybe False (max 0 lo >) hi || hi == Just 0 -> falseP
        | otherwise -> go a
    firstOfSequence = \case
      [] -> falseP
      item : items -> go item
        >|< (snd (null1With onNull item) >&< firstOfSequence items)

-- | The first tokens of a CFG `RegEx`, narrowed by any leading 1-token
-- lookaheads.
first1
  :: Categorized token
  => Map String (Lookahead1 token)
  -> Map String (TokenClass token)
  -> RegEx token String
  -> TokenClass token
first1 ns fs = first1With
  (\name -> Map.findWithDefault falseP name ns)
  (\name -> Map.findWithDefault falseP name fs)

{- | A conflict keeping a grammar from being @LL(1)@,
in a rule, or `Nothing` for the start expression,
of a sort, with the tokens in conflict, at a subexpression.
-}
data LL1Conflict token = LL1Conflict
  { conflictRule :: Maybe String
  , conflictSort :: LL1ConflictSort
  , conflictTokens :: TokenClass token
  , conflictAt :: RegEx token String
  }
deriving stock instance Categorized token => Eq (LL1Conflict token)
deriving stock instance Categorized token => Ord (LL1Conflict token)
deriving stock instance
  (Categorized token, Show token, Show (Categorize token))
    => Show (LL1Conflict token)

-- | Sorts of t'LL1Conflict'.
data LL1ConflictSort
  = LL1FirstFirst
  -- ^ alternatives which start with the same tokens
  | LL1FirstFollow
  -- ^ an option, repetition or nullable alternative which starts
  -- with tokens which may follow it
  | LL1NullableAlternatives
  -- ^ alternatives which both match the empty word
  | LL1NullableFirst
  -- ^ a nullable alternative before one which consumes tokens
  | LL1NullableRepetition
  -- ^ an option or repetition of a pattern which matches the empty word
  | LL1LeftRecursion
  -- ^ a rule which calls itself before consuming a token
  deriving stock (Eq, Ord, Show, Read, Enum, Bounded)

-- instances
instance Bifunctor (Bnf name) where
  bimap f g (Bnf start rules) = Bnf (g start) (fmap f rules)
instance Bifoldable (Bnf name) where
  bifoldMap f g (Bnf start rules) = g start <> foldMap f rules
instance Bitraversable (Bnf name) where
  bitraverse f g (Bnf start rules) = Bnf <$> g start <*> traverse f rules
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
