{- |
Module      : Control.Lens.Grammar.Machine
Description : matching & transducers
Copyright   : (C) 2026 - Eitan Chatav
License     : BSD-style (see the file LICENSE)
Maintainer  : Eitan Chatav <eitan.chatav@gmail.com>
Stability   : provisional
Portability : non-portable
-}

module Control.Lens.Grammar.Machine
  ( -- * Matching
    Matching (..)
    -- * Transducer
  , transducer
  , ParseTree (..)
  , parseForest
  , printForest
  , languageSample
  , expectNext
  , unreachableRules
  , Transducer
  ) where

import Control.Lens
import Control.Lens.Extras
import Control.Lens.Grammar.BackusNaur
import Control.Lens.Grammar.RegEx
import Control.Lens.Grammar.Token
import Control.Monad (foldM, guard)
import Data.Foldable (toList)
import qualified Data.IntMap.Strict as IntMap
import Data.IntMap.Strict (IntMap)
import qualified Data.IntSet as IntSet
import Data.IntSet (IntSet)
import qualified Data.Map.Strict as Map
import Data.Map.Strict (Map)
import Data.Monoid.Disjunctive
import qualified Data.Set as Set
import Data.Set (Set)
import Data.Void (Void, vacuous)

-- | Does a word match a pattern?
class Matching word pattern | pattern -> word where
  (=~) :: word -> pattern -> Bool
  infix 2 =~
-- instances
instance Categorized token
  => Matching token (TokenClass token) where
    tok =~ cls = tokenClass cls tok
instance Categorized token
  => Matching [token] (Transducer token) where
    word =~ et = acceptsChart n chart
      where
        (n, chart) = prefixGen et word
instance (name ~ String, Categorized token)
  => Matching [token] (Bnf name (RegEx token String) (RegEx token String)) where
    word =~ bnf = word =~ transducer bnf
instance Categorized token
  => Matching [token] (RegEx token String) where
    word =~ pattern = word =~ transducer (pure pattern)
instance Categorized token
  => Matching [token] (RegEx token Void) where
    word =~ pattern = word =~ transducer (pure (vacuous pattern))
instance Matching s (APrism s t a b) where
  word =~ pattern = is pattern word

{-| A t'Transducer' is a tuple

@
T = (Σ, Δ, Q, I ⊆ Q, F ∈ Q, transition ⊆ Q × (Σ ∪ ∆) × Q, output ⊆ Q × ∆)
@

* @Σ@ is a (possibly infinite) set of terminal token classes, represented by t'TokenClass'es.
* @Δ@ is a finite set of nonterminals, the names of rules.
* @Q@ is a finite set of states.
* @I@ are the initial states, of the starting rule.
* @F@ is a final state.
* @transition@ is a relation of token class, nonterminal & lookahead
transitions.
* @output@ is a relation of states which complete nonterminals.
-}
data Transducer token = Transducer
  { transducerRelations :: IntMap (TransducerStep token)
  , transducerRules :: Map String (IntSet, Int, Bool)
  -- ^ entry states, final state, and precomputed nullability per rule
  , transducerStarts :: IntSet
  -- ^ an index into `transducerRelations` for the starting rule
  }

-- | A `TransducerStep` in a t'Transducer'.
data TransducerStep token
  = TransitionTokenClass (TokenClass token) IntSet
  | TransitionNonTerminal String IntSet
  | TransitionNotFollowedBy (Transducer token) IntSet
  | EmitNonTerminal String

{- | Compile a `RegEx`tended t'Bnf' into a t'Transducer',
using a combination of Thompson's algorithm for regular expressions
and Earley's algorithm for context-free grammars. See Jim & Mandelbaum,
[Efficient Earley Parsing with Regular Right-hand Sides]
(http://trevorjim.com/papers/ldta-2009.pdf),
and McIlroy, [Enumerating the strings of regular languages]
(https://www.cs.dartmouth.edu/~doug/nfa.pdf).

A transducer is a form of finite state machine
that can be run in various ways like
`=~`, `expectNext`, `languageSample`, `parseForest`, `printForest`
& `unreachableRules`.
-}
transducer
  :: Bnf String (RegEx token String) (RegEx token String) -> Transducer token
transducer (Bnf start rules) = Transducer
  { transducerRelations = IntMap.fromList allStates
  , transducerRules = Map.fromList
      [ ( n
        , ( Map.findWithDefault IntSet.empty n firstsMap
          , finalMap Map.! n
          , Set.member n nullSet
          )
        )
      | n <- Map.keys rules
      ]
  , transducerStarts = startStates
  }

  where

    rexNullable nm = \case
      SeqEmpty -> True
      NonTerminal n -> Set.member n nm
      Sequence x y zs -> all (rexNullable nm) (x : y : zs)
      KleeneStar _ -> True
      KleeneOpt _ -> True
      KleenePlus x -> rexNullable nm x
      KleeneQuant lo hi x
        | maybe False (max 0 lo >) hi -> False
        | otherwise -> lo <= 0 || rexNullable nm x
      Alternate x y zs -> any (rexNullable nm) (x : y : zs)
      Class _ -> False
      NotFollowedBy _ -> False

    ruleNames = Map.keys rules

    iterNull ns =
      let ns' = Map.keysSet (Map.filter (rexNullable ns) rules)
      in if ns == ns' then ns else iterNull ns'

    nullSet = iterNull Set.empty

    transducerAcceptId0 = 0

    (finalMap, nextIdAfterFinals) =
      foldl' alloc (Map.empty, transducerAcceptId0 + 1) ruleNames
      where alloc (m, i) n = (Map.insert n i m, i + 1)

    finalStatesList = [(finalMap Map.! n, EmitNonTerminal n) | n <- ruleNames]

    (rulesStatesList, firstsMap, nextIdAfterRules) =
      foldl' compileRule ([], Map.empty, nextIdAfterFinals) (Map.toList rules)
      where
        compileRule (sts, fm, nid) (name, prod) =
          let finalId = finalMap Map.! name
              (newFirsts, newSts, nid', bypass) =
                thompson prod nid (IntSet.singleton finalId)
              entryFirsts =
                newFirsts <> bypassStates bypass (IntSet.singleton finalId)
          in (sts <> newSts, Map.insert name entryFirsts fm, nid')

    (startFirsts, startStatesRaw, _, startBypass) =
      thompson start nextIdAfterRules (IntSet.singleton transducerAcceptId0)

    startStates =
      startFirsts <> bypassStates startBypass (IntSet.singleton transducerAcceptId0)

    allStates = finalStatesList <> rulesStatesList <> startStatesRaw

    bypassStates True = id
    bypassStates False = const IntSet.empty

    thompson rex nextId dests = case rex of
        SeqEmpty -> (IntSet.empty, [], nextId, True)
        NonTerminal name ->
          ( IntSet.singleton nextId
          , [(nextId, TransitionNonTerminal name dests)]
          , nextId + 1
          , False
          )
        Sequence rex0 rex1 rexes ->
          let
            rest = case rexes of
              [] -> rex1
              rex2 : rexes' -> Sequence rex1 rex2 rexes'
            (firsts1, states1, nextId1, bypass1) = thompson rest nextId dests
            (firsts0, states0, nextId0, bypass0) =
              thompson rex0 nextId1 (firsts1 <> bypassStates bypass1 dests)
          in
            ( firsts0 <> bypassStates bypass0 firsts1
            , states0 <> states1
            , nextId0
            , bypass0 && bypass1
            )
        KleeneStar rex0 ->
          let
            (firsts, states, nextId', _) = thompson rex0 nextId (firsts <> dests)
          in
            (firsts, states, nextId', True)
        KleeneOpt rex0 ->
          let
            (firsts, states, nextId', _) = thompson rex0 nextId dests
          in
            (firsts, states, nextId', True)
        KleenePlus rex0 ->
          let
            (firsts, states, nextId', bypass) = thompson rex0 nextId (firsts <> dests)
          in
            (firsts, states, nextId', bypass)
        KleeneQuant lo hi rex0
          | lo < 0 -> thompson (KleeneQuant 0 hi rex0) nextId dests
          | maybe False (lo >) hi -> (IntSet.empty, [], nextId, False)
          | otherwise ->
              let
                consSeq x SeqEmpty = x
                consSeq x (Sequence y z zs) = Sequence x y (z : zs)
                consSeq x y = Sequence x y []
                rest = case hi of
                  Nothing -> KleeneStar rex0
                  Just m ->
                    foldr (\_ acc -> KleeneOpt (consSeq rex0 acc)) SeqEmpty
                      [1 .. m - lo]
                expanded = foldr (\_ acc -> consSeq rex0 acc) rest [1 .. lo]
              in thompson expanded nextId dests
        Class cls@(TokenClass xs ts)
          | Set.null xs && Set.null ts -> (IntSet.empty, [], nextId, False)
          | otherwise ->
              ( IntSet.singleton nextId
              , [(nextId, TransitionTokenClass cls dests)]
              , nextId + 1
              , False
              )
        NotFollowedBy inner ->
          ( IntSet.singleton nextId
          , [ ( nextId
              , TransitionNotFollowedBy
                  (transducer (Bnf (vacuous inner) Map.empty))
                  dests
              )
            ]
          , nextId + 1
          , False
          )
        Alternate rex0 rex1 rexes ->
          let
            rest = case rexes of
              [] -> rex1
              rex2 : rexes' -> Alternate rex1 rex2 rexes'
            (firsts1, states1, nextId1, bypass1) = thompson rest nextId dests
            (firsts0, states0, nextId0, bypass0) = thompson rex0 nextId1 dests
          in
            ( firsts0 <> firsts1
            , states0 <> states1
            , nextId0
            , bypass0 || bypass1
            )

{- | A concrete syntax tree of a t'Transducer' parse:
either a single scanned `ParseToken` leaf, or a named `ParseRule`
wrapping the forest of its derivation.

`Data.Foldable.toList` yields the tree's tokens in order.
-}
data ParseTree token
  = ParseToken token
  | ParseRule String [ParseTree token]
  deriving stock (Eq, Ord, Show, Read, Functor, Foldable, Traversable)

{- | All concrete parse forests of the longest accepted prefix of a
string of tokens, together with the remaining unparsed tokens.
Each element of the outer list is one complete parse of the accepted prefix.
-}
parseForest
  :: Categorized token
  => Transducer token
  -> [token] -- ^ string
  -> ([[ParseTree token]], [token])
  {- ^ parse forests & remaining unparsed tokens -}
parseForest et word =
  ( map reverse (itemForests Set.empty Nothing 0 acceptedLen 0)
  , drop acceptedLen word
  )
  where
    (n, chart) = prefixGen et word
    relations = transducerRelations et
    acceptedLen = maximum (0 : [j | j <- [0 .. n], acceptsChart j chart])

    itemsAt j = IntMap.findWithDefault IntMap.empty j chart

    edgesAt :: IntMap (IntMap [edge]) -> Int -> Int -> [edge]
    edgesAt table pos stateId = IntMap.findWithDefault [] stateId
      (IntMap.findWithDefault IntMap.empty pos table)

    insertEdges :: edge -> IntSet -> IntMap [edge] -> IntMap [edge]
    insertEdges edge dests acc = IntSet.foldr
      (\stateId m -> IntMap.insertWith (++) stateId [edge] m)
      acc
      dests

    scanBack = IntMap.fromList
      [ (end, backRow (end - 1) input)
      | (end, input) <- zip [1 .. acceptedLen] word
      ]
      where
        backRow prev input = IntMap.foldrWithKey step IntMap.empty (itemsAt prev)
          where
            step prevState origins acc =
              case IntMap.lookup prevState relations of
                Just (TransitionTokenClass cls dests) | tokenClass cls input ->
                  insertEdges (prevState, origins, input) dests acc
                _ -> acc

    completeBack = IntMap.fromList
      [ (split, IntMap.foldrWithKey step IntMap.empty (itemsAt split))
      | split <- [0 .. acceptedLen]
      ]
      where
        step caller origins acc = case IntMap.lookup caller relations of
          Just (TransitionNonTerminal name dests) ->
            insertEdges (caller, origins, name) dests acc
          _ -> acc

    laBack = IntMap.fromList
      [ (pos, IntMap.foldrWithKey (step pos) IntMap.empty (itemsAt pos))
      | pos <- [0 .. acceptedLen]
      ]
      where
        step pos prevState origins acc =
          case IntMap.lookup prevState relations of
            Just (TransitionNotFollowedBy innerEt dests)
              | not (matchesAnyPrefix innerEt (drop pos word)) ->
                  insertEdges (prevState, origins) dests acc
            _ -> acc

    entryStates Nothing = transducerStarts et
    entryStates (Just name) =
      maybe IntSet.empty (\(firsts, _, _) -> firsts)
        (Map.lookup name (transducerRules et))

    itemForests guards entry origin end stateId
      | Set.member itemKey guards = []
      | otherwise =
          baseForests <> scannedForests <> lookaheadForests <> completedForests
      where
        itemKey = Left (entry, origin, end, stateId)
        guards' = Set.insert itemKey guards

        baseForests
          | end == origin && IntSet.member stateId (entryStates entry) = [[]]
          | otherwise = []

        scannedForests
          | end <= origin = []
          | otherwise =
              [ ParseToken input : revPrefix
              | (prevState, origins, input) <- edgesAt scanBack end stateId
              , IntSet.member origin origins
              , let prev = end - 1
              , revPrefix <- itemForests guards' entry origin prev prevState
              ]

        lookaheadForests =
          [ revForest
          | (prevState, origins) <- edgesAt laBack end stateId
          , IntSet.member origin origins
          , revForest <- itemForests guards' entry origin end prevState
          ]

        completedForests =
          [ subtree : revPrefix
          | split <- [origin .. end]
          , (caller, origins, name) <- edgesAt completeBack split stateId
          , IntSet.member origin origins
          , revPrefix <- itemForests guards' entry origin split caller
          , subtree <- ruleTrees guards' name split end
          ]

    ruleTrees guards name start end
      | Set.member ruleKey guards = []
      | otherwise = case Map.lookup name (transducerRules et) of
          Nothing -> []
          Just (_, finalState, _) ->
            [ ParseRule name (reverse revSubtrees)
            | revSubtrees <-
                itemForests guards' (Just name) start end finalState
            ]
      where
        ruleKey = Right (name, start, end)
        guards' = Set.insert ruleKey guards

{- | Validate a concrete parse forest against a t'Transducer' in the context
of a trailing token suffix, prepending its tokens onto the suffix if valid.

Dual to `parseForest`: for every forest @f@ in @fst (parseForest et word)@,
@printForest et f (snd (parseForest et word)) == Just word@.
-}
printForest
  :: Categorized token
  => Transducer token
  -> [ParseTree token] -- ^ parse forest
  -> [token] -- ^ trailing tokens (for lookahead checks; @[]@ for full words)
  -> Maybe [token]
printForest et forest rest = do
  (endStates, _) <- runSequence (transducerStarts et) forest fullInput
  guard (IntSet.member 0 endStates)
  pure fullInput
  where
    relations = transducerRelations et
    fullInput = concatMap toList forest <> rest

    closeLa suffix = go
      where
        go states =
          let next = IntSet.foldr step states states
          in if next == states then states else go next
        step s acc = case IntMap.lookup s relations of
          Just (TransitionNotFollowedBy innerEt ds)
            | not (matchesAnyPrefix innerEt suffix) -> acc <> ds
          _ -> acc

    runSequence states0 items suffix0 =
      foldM stepTree (closeLa suffix0 states0, suffix0) items

    stepTree (states, suffix) = \case
      ParseToken tok -> do
        suffix' <- case suffix of
          _ : xs -> Just xs
          [] -> Nothing
        let next = IntSet.foldr (scanTok tok) IntSet.empty states
        guard (not (IntSet.null next))
        pure (closeLa suffix' next, suffix')
      ParseRule name kids -> do
        let next = IntSet.foldr (callRule name) IntSet.empty states
        guard (not (IntSet.null next))
        (ruleEntry, finalId, _) <- Map.lookup name (transducerRules et)
        (ruleEnd, suffix') <- runSequence ruleEntry kids suffix
        guard (IntSet.member finalId ruleEnd)
        pure (closeLa suffix' next, suffix')

    scanTok tok s acc = case IntMap.lookup s relations of
      Just (TransitionTokenClass cls ds) | tokenClass cls tok -> acc <> ds
      _ -> acc

    callRule name s acc = case IntMap.lookup s relations of
      Just (TransitionNonTerminal n ds) | n == name -> acc <> ds
      _ -> acc

-- | How negative lookaheads are evaluated during Earley chart closure.
data LaPolicy
  = LaExact    -- ^ Exact remaining suffix is known (=~ and parseForest).
  | LaMustPass -- ^ Finite prefix: lookahead passes only if inner is dead.
  | LaMayPass  -- ^ Finite prefix: lookahead passes unless inner has matched.
  | LaPass     -- ^ Pass every lookahead, as ε, over-approximating
               -- (languageSample filters its sampled words by =~).

-- | Three-way outcome of running a lookahead pattern against a finite prefix.
data PrefixOutcome = PrefixMatched | PrefixDead | PrefixLive
  deriving stock (Eq)

-- | Run a lookahead transducer across a word under a policy, returning
-- `True` as soon as it accepts, or @onEnd j chart@ when the word ends.
runPrefixWith
  :: Categorized token
  => LaPolicy
  -> (Int -> IntMap (IntMap IntSet) -> Bool)
  -> Transducer token
  -> [token]
  -> Bool
runPrefixWith policy onEnd et word =
  go 0 (initialChartWith et policy word) word
  where
    go j chart rest
      | acceptsChart j chart = True
      | otherwise = case rest of
          [] -> onEnd j chart
          x : xs
            | IntMap.null scanned -> False
            | otherwise -> go (j + 1) closed xs
            where
              scanned = scanFrom et j x chart
              closed = closeChartAt et policy xs (j + 1)
                (IntMap.insert (j + 1) scanned chart)

-- | Does some prefix of the word match the transducer?
matchesAnyPrefix
  :: Categorized token => Transducer token -> [token] -> Bool
matchesAnyPrefix = runPrefixWith LaExact (\_ _ -> False)

-- | Evaluate a lookahead transducer against a finite known prefix:
-- `PrefixMatched` iff every extension matches, `PrefixDead` iff no extension
-- can match, and `PrefixLive` otherwise.
evalPrefixOutcome
  :: Categorized token => Transducer token -> [token] -> PrefixOutcome
evalPrefixOutcome et word
  | runPrefixWith LaMustPass (\_ _ -> False) et word = PrefixMatched
  | runPrefixWith LaMayPass (hasScannerAt et) et word = PrefixLive
  | otherwise = PrefixDead

hasScannerAt :: Transducer token -> Int -> IntMap (IntMap IntSet) -> Bool
hasScannerAt et j chart = any isScanner (IntMap.keys eJ)
  where
    eJ = IntMap.findWithDefault IntMap.empty j chart
    isScanner s = case IntMap.lookup s (transducerRelations et) of
      Just (TransitionTokenClass _ _) -> True
      _ -> False

prefixGen
  :: Categorized token
  => Transducer token
  -> [token]
  -> (Int, IntMap (IntMap IntSet))
prefixGen et = prefixGenWith et LaExact

prefixGenWith
  :: Categorized token
  => Transducer token
  -> LaPolicy
  -> [token]
  -> (Int, IntMap (IntMap IntSet))
prefixGenWith et policy word =
  go 0 (initialChartWith et policy word) word
  where
    go j chart [] = (j, chart)
    go j chart (x : xs)
      | IntMap.null scanned = (j + 1, closed)
      | otherwise = go (j + 1) closed xs
      where
        scanned = scanFrom et j x chart
        closed = closeChartAt et policy xs (j + 1)
          (IntMap.insert (j + 1) scanned chart)

scanFrom
  :: Categorized token
  => Transducer token
  -> Int
  -> token
  -> IntMap (IntMap IntSet)
  -> IntMap IntSet
scanFrom et j input chart = IntMap.foldrWithKey advance IntMap.empty eJ
  where
    eJ = IntMap.findWithDefault IntMap.empty j chart
    advance s origs acc = case IntMap.lookup s (transducerRelations et) of
      Just (TransitionTokenClass cls ds) | tokenClass cls input ->
        IntSet.foldr
          (\d -> IntMap.insertWith IntSet.union d origs) acc ds
      _ -> acc

{- | What token is expected next?
The scanner frontier, `expectNext` returns the t'TokenClass'
that can be scanned next after the given input prefix.
A `falseP` result means the current chart has no scanner transitions,
i.e. the prefix is a dead end for recognition.
In the presence of `Control.Lens.Grammar.BackusNaur.notFollowedBy`, lookaheads
decided by the prefix
are enforced exactly; those still live at the end of the prefix are
over-approximated soundly since tokens beyond the prefix are unknown.
-}
expectNext
  :: Categorized token
  => Transducer token -> [token] {- ^ prefix -} -> TokenClass token
expectNext et word = anyP fst (scanClassOptions et n chart)
  where
    (n, chart) = prefixGenWith et LaMayPass word

{- |
Rule names that can never be entered from the start
expression — dead productions. A non-empty result is a grammar-hygiene
warning: those rules can be deleted without changing the recognized language.
-}
unreachableRules :: Transducer token -> Set String
unreachableRules et =
  Map.keysSet (transducerRules et) `Set.difference` called
  where
    called = bfs (transducerStarts et) IntSet.empty Set.empty

    bfs frontier seen calls
      | IntSet.null fresh = calls
      | otherwise = bfs next (seen <> fresh) calls'
      where
        fresh = IntSet.difference frontier seen
        (next, calls') = IntSet.foldr step (IntSet.empty, calls) fresh

    step s (acc, cs) = case IntMap.lookup s (transducerRelations et) of
      Just (TransitionTokenClass _ ds) -> (acc <> ds, cs)
      Just (TransitionNotFollowedBy _ ds) -> (acc <> ds, cs)
      Just (TransitionNonTerminal name ds) ->
        let firsts = maybe IntSet.empty (\(fs, _, _) -> fs)
              (Map.lookup name (transducerRules et))
        in (acc <> ds <> firsts, Set.insert name cs)
      Just (EmitNonTerminal _) -> (acc, cs)
      Nothing -> (acc, cs)

{- |
`languageSample` lazily produces words in a language from shortest to longest.
However since t'TokenClass'es can resolve to infinite sets of tokens,
and the relevant case of `Char` tokens while not infinite is huge,
it samples tokens in an `Applicative` `Tokenized` functor.
Tokens are `Bounded` & `Enum`, to tell which classes have any,
since the others have no words.

Lookaheads, by `Control.Lens.Grammar.BackusNaur.notFollowedBy`,
are decided by a word's tokens, rather than by their classes.
So words are sampled as if lookaheads always pass,
& the sampled words which fail them are filtered out by `=~`,
so that every word sampled satisfies `=~`.
Since filtered words aren't resampled, and filtering may leave
only finitely many words, as of @a*(?!a)a@, which has none,
taking more words than lookaheads leave doesn't terminate.
-}
languageSample
  :: ( Bounded token, Enum token
     , Tokenized token (f token), Applicative f
     )
  => Transducer token -- ^ transducer
  -> f [[token]]
languageSample transducer0 =
  (if lookahead then filter (=~ transducer0) else id)
    <$> sequenceA (fmap sampleWord classWords)
  where

    lookahead = any
      (\case TransitionNotFollowedBy _ _ -> True; _ -> False)
      (transducerRelations transducer0)

    -- States which lead to no word would be searched without end.
    et = transducer0
      { transducerRelations = IntMap.restrictKeys
          (transducerRelations transducer0) (productiveStates transducer0) }

    classWords = enumerateByLength [(0, [], initialChart et)]

    sampleWord = traverse tokenClass . reverse

    enumerateByLength [] = []
    enumerateByLength frontier =
      accepted <> enumerateByLength (concatMap expand frontier)
      where
        accepted =
          [revWord | (j, revWord, chart) <- frontier, acceptsChart j chart]

    expand (j, revWord, chart) =
      [ (j + 1, cls : revWord, nextChart)
      | (cls, nextChart) <- scanClassOptions et j chart
      ]

-- States from which some tokens lead to the end of the start or a rule.
productiveStates
  :: (Categorized token, Bounded token, Enum token)
  => Transducer token -> IntSet
productiveStates et = grow (IntSet.singleton 0)
  where
    grow states
      | states' == states = states
      | otherwise = grow states'
      where
        states' = states <> IntMap.keysSet (IntMap.filter leads relations)
        leadOn = not . IntSet.disjoint states
        leads = \case
          TransitionTokenClass _ ds -> leadOn ds
          TransitionNotFollowedBy _ ds -> leadOn ds
          TransitionNonTerminal name ds -> leadOn ds && ruleLeads name
          EmitNonTerminal _ -> True
        ruleLeads name = case Map.lookup name (transducerRules et) of
          Just (firsts, _, isNull) -> isNull || leadOn firsts
          Nothing -> False
    relations = IntMap.filter hasTokens (transducerRelations et)
    hasTokens = \case
      TransitionTokenClass cls@(TokenClass xs ts) _ ->
        not (Set.null xs)
          || (not (Set.null ts) && any (=~ cls) [minBound .. maxBound])
      _ -> True

initialChart
  :: Categorized token
  => Transducer token
  -> IntMap (IntMap IntSet)
initialChart et = initialChartWith et LaPass []

initialChartWith
  :: Categorized token
  => Transducer token
  -> LaPolicy
  -> [token]
  -> IntMap (IntMap IntSet)
initialChartWith et policy suffix =
  closeChartAt et policy suffix 0 (IntMap.singleton 0 initialE0)
  where
    initialE0 = IntMap.fromList
      [ (s, IntSet.singleton 0) | s <- IntSet.toList (transducerStarts et) ]

-- Accept iff (q_accept, 0) is in E_n.
acceptsChart
  :: Int
  -> IntMap (IntMap IntSet)
  -> Bool
acceptsChart j chart = IntSet.member 0 acceptOrigins
  where
    eJ = IntMap.findWithDefault IntMap.empty j chart
    acceptOrigins = IntMap.findWithDefault IntSet.empty 0 eJ

-- Group all scanner moves from E_j by token class; each result also carries the
-- closed successor chart at j+1.
scanClassOptions
  :: Categorized token
  => Transducer token
  -> Int
  -> IntMap (IntMap IntSet)
  -> [(TokenClass token, IntMap (IntMap IntSet))]
scanClassOptions et j chart =
  [ ( cls
    , closeChartAt et LaPass [] (j + 1) (IntMap.insert (j + 1) scanned chart)
    )
  | (cls, scanned) <- Map.toAscList grouped
  ]
  where
    grouped = IntMap.foldrWithKey advance Map.empty eJ
    eJ = IntMap.findWithDefault IntMap.empty j chart

    advance s origs acc = case IntMap.lookup s (transducerRelations et) of
      Just (TransitionTokenClass cls ds) ->
        Map.insertWith (IntMap.unionWith IntSet.union) cls scanned acc
        where
          scanned = IntSet.foldr
            (\d -> IntMap.insertWith IntSet.union d origs) IntMap.empty ds
      _ -> acc

closeChartAt
  :: Categorized token
  => Transducer token
  -> LaPolicy
  -> [token]
  -> Int
  -> IntMap (IntMap IntSet)
  -> IntMap (IntMap IntSet)
closeChartAt et policy suffix j initialChart0 =
  IntMap.insert j (loop initialWork initialEJ IntMap.empty Set.empty)
    initialChart0
  where
    initialEJ = IntMap.findWithDefault IntMap.empty j initialChart0
    initialWork =
      [ (s, i) | (s, os) <- IntMap.toList initialEJ, i <- IntSet.toList os ]

    laPasses innerEt = case policy of
      LaExact -> not (matchesAnyPrefix innerEt suffix)
      LaMustPass -> evalPrefixOutcome innerEt suffix == PrefixDead
      LaMayPass -> evalPrefixOutcome innerEt suffix /= PrefixMatched
      LaPass -> True

    -- For fixed i < j, E_i does not change while closing E_j. Cache an index
    -- from nonterminal name to caller origins/continuations to speed completion.
    -- IntMap key: origin index i
    -- Map key: nonterminal name
    -- Value: list of (caller origins, continuation destinations)

    -- Earley closure at E_j: apply predict/complete until fixed point.
    -- nullAtJ tracks rules that completed empty at j (e.g. via lookahead)
    -- so later predictions of the same rule at j still advance their callers.
    loop [] eJ _ _ = eJ
    loop ((s, i) : rest) eJ callerCache nullAtJ =
      case IntMap.lookup s (transducerRelations et) of
        Just (TransitionNotFollowedBy innerEt ds) ->
          let
            laItems =
              if laPasses innerEt
                then [(d, i) | d <- IntSet.toList ds]
                else []
            (eJ', new) = addEarleyItems laItems eJ
          in loop (new <> rest) eJ' callerCache nullAtJ
        Just (TransitionNonTerminal name ds) ->
          let
            (firsts, _, isNull) = Map.findWithDefault
              (IntSet.empty, 0, False) name (transducerRules et)
            predItems = [(f, j) | f <- IntSet.toList firsts]
            nullItems =
              if isNull || Set.member name nullAtJ
                then [(d, i) | d <- IntSet.toList ds]
                else []
            (eJ', new) = addEarleyItems (predItems <> nullItems) eJ
          in loop (new <> rest) eJ' callerCache nullAtJ
        Just (EmitNonTerminal name) ->
          let
            nullAtJ' = if i == j then Set.insert name nullAtJ else nullAtJ
            (ixed, callerCache') = callerEntries i eJ callerCache
            callerRows = Map.findWithDefault [] name ixed
            completions =
              [ (d, i')
              | (os, ds) <- callerRows
              , i' <- IntSet.toList os
              , d <- IntSet.toList ds
              ]
            (eJ', new) = addEarleyItems completions eJ
          in loop (new <> rest) eJ' callerCache' nullAtJ'
        _ -> loop rest eJ callerCache nullAtJ

    callerEntries i eJ callerCache
      -- E_j mutates during closure, so do not cache index for i == j.
      | i == j = (buildCallerIndex eJ, callerCache)
      | otherwise = case IntMap.lookup i callerCache of
          Just ixed -> (ixed, callerCache)
          Nothing ->
            let
              eI = IntMap.findWithDefault IntMap.empty i initialChart0
              ixed = buildCallerIndex eI
            in (ixed, IntMap.insert i ixed callerCache)

    buildCallerIndex eI = IntMap.foldrWithKey step Map.empty eI
      where
        step t os acc = case IntMap.lookup t (transducerRelations et) of
          Just (TransitionNonTerminal n ds) ->
            Map.insertWith (++) n [(os, ds)] acc
          _ -> acc

    addEarleyItems items eJ = foldl' ins (eJ, []) items
      where
        ins (acc, new) (state, origin) =
          let os = IntMap.findWithDefault IntSet.empty state acc
          in if IntSet.member origin os
            then (acc, new)
            else
              (IntMap.insert state (IntSet.insert origin os) acc
              , (state, origin) : new)
