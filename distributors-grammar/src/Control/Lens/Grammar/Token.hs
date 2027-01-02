{-# LANGUAGE TypeFamilyDependencies #-}
{- |
Module      : Control.Lens.Grammar.Token
Description : lexical tokens
Copyright   : (C) 2026 - Eitan Chatav
License     : BSD-style (see the file LICENSE)
Maintainer  : Eitan Chatav <eitan.chatav@gmail.com>
Stability   : provisional
Portability : non-portable
-}

module Control.Lens.Grammar.Token
  ( -- * Tokenized
    Tokenized (..)
  , satisfy
  , tokens
    -- * Categorized
  , Categorized (..)
  , GeneralCategory (..)
    -- * TokenClass
  , TokenClass (..)
  , TokenTest (..)
  , CategoryTest (..)
  ) where

import Control.Lens
import Control.Lens.PartialIso
import Data.Bifunctor.Joker
import Data.Char
import Data.Foldable
import Data.Profunctor
import Data.Monoid.Disjunctive
import Data.Profunctor.Monoidal
import Data.Proxy (Proxy (..))
import Data.Set (Set)
import qualified Data.Set as Set
import GHC.Generics (Generic)
import Data.Word
import Control.Monad.State (StateT, state)
import System.Random (RandomGen, Random, random, randomR)
import Test.QuickCheck.Arbitrary
import Test.QuickCheck.Gen (Gen)
import qualified Test.QuickCheck.Gen as Gen
import Text.ParserCombinators.ReadP (ReadP)
import qualified Text.ParserCombinators.ReadP as ReadP

-- $setup
-- >>> import Data.Monoid.Disjunctive
-- >>> import Data.Proxy (Proxy)
-- >>> import Data.Word (Word8)

{- | `Categorized` provides an injective type family `Categorize`
and a function to `categorize` tokens into disjoint categories.
By default, all tokens of a type share a single category,
@Proxy token@.

>>> :kind! Categorize Char
Categorize Char :: *
= GeneralCategory

>>> :kind! Categorize Word8
Categorize Word8 :: *
= Proxy Word8

>>> categorize 'a'
LowercaseLetter

A `Char`'s category is that of the version of Unicode which is
`GHC.Unicode.unicodeVersion`, of the @base@ it's compiled with.
-}
class (Ord token, Ord (Categorize token), Enum (Categorize token))
  => Categorized token where
  type Categorize token = cat | cat -> token
  type Categorize token = Proxy token
  categorize :: token -> Categorize token
  default categorize
    :: Categorize token ~ Proxy token => token -> Categorize token
  categorize _ = Proxy
instance Categorized Char where
  type Categorize Char = GeneralCategory
  categorize = generalCategory
instance Categorized Word8
instance Categorized ()

{- | `Tokenized` combinators for constructing lexical tokens.
Each is a `tokenClass`, by default.

> prop> anyToken = tokenClass anyToken
> prop> token = tokenClass . token
> prop> oneOf = tokenClass . oneOf
> prop> notOneOf = tokenClass . notOneOf
> prop> asIn = tokenClass . asIn
> prop> notAsIn = tokenClass . notAsIn

-}
class Categorized token => Tokenized token p | p -> token where
  {- | Any single token. -}
  anyToken :: p
  anyToken = tokenClass anyToken

  {- | A single specified `token`. -}
  token :: token -> p
  token = tokenClass . token

  {- | A single token which is `oneOf` a set.

  > prop> token x = oneOf [x]

  -}
  oneOf :: Foldable f => f token -> p
  oneOf = tokenClass . oneOf

  {- | A single token which is `notOneOf` a set.

  > prop> anyToken = notOneOf []

  -}
  notOneOf :: Foldable f => f token -> p
  notOneOf = tokenClass . notOneOf

  {- | A single token which is `asIn` a category. -}
  asIn :: Categorize token -> p
  asIn = tokenClass . asIn

  {- | A single token which is `notAsIn` a category. -}
  notAsIn :: Categorize token -> p
  notAsIn = tokenClass . notAsIn

  {- | A single token in a t'TokenClass'.
  When `Tokenized` is a `DisjunctiveMonoid`,
  then `tokenClass` is expected to act homomorphically on disjunction.

  > prop> falseP = tokenClass falseP
  > prop> tokenClass x >|< tokenClass y = tokenClass (x >|< y)

  Likewise, when `Tokenized` is `Control.Applicative.Alternative`,

  > prop> empty = tokenClass falseP
  > prop> tokenClass x <|> tokenClass y = tokenClass (x >|< y)

  -}
  tokenClass :: TokenClass token -> p

{- | A single token that satisfies a predicate. -}
satisfy
  :: (Tokenized a (p a a), Choice p, Cochoice p)
  => (a -> Bool) -> p a a
satisfy f = satisfied f >?< anyToken

{- | A specified stream of `tokens`. -}
tokens
  :: ( Foldable f, Tokenized a (p a a)
     , Monoidal p, Choice p
     , AsEmpty s, Cons s s a a
     )
  => f a -> p s s
tokens = foldr ((>:<) . token) asEmpty

{- | t'TokenClass' forms a `Tokenized` `BooleanAlgebra`,
such that the following invariants hold.

> prop> trueP = anyToken
> prop> trueP = notOneOf []
> prop> falseP = oneOf []
> prop> notP . oneOf = notOneOf
> prop> notP . notOneOf = oneOf
> prop> notP . asIn = notAsIn
> prop> notP . notAsIn = asIn

A t'TokenClass' accepts a token which is one of its `oneOfTokens`,
or passes one of its `orTokenTests`. Both are sets, since the
alternatives of a class of tokens have no order.
The test which every token passes is alone.

>>> falseP :: TokenClass Char
TokenClass {oneOfTokens = fromList "", orTokenTests = fromList []}

>>> anyToken :: TokenClass Char
TokenClass {oneOfTokens = fromList "", orTokenTests = fromList [TokenTest {notOneOfTokens = fromList "", andCategoryTest = NotAsIn (fromList [])}]}

>>> token 'a' :: TokenClass Char
TokenClass {oneOfTokens = fromList "a", orTokenTests = fromList []}

>>> oneOf "ab" :: TokenClass Char
TokenClass {oneOfTokens = fromList "ab", orTokenTests = fromList []}

>>> notOneOf "ab" :: TokenClass Char
TokenClass {oneOfTokens = fromList "", orTokenTests = fromList [TokenTest {notOneOfTokens = fromList "ab", andCategoryTest = NotAsIn (fromList [])}]}

>>> asIn UppercaseLetter :: TokenClass Char
TokenClass {oneOfTokens = fromList "", orTokenTests = fromList [TokenTest {notOneOfTokens = fromList "", andCategoryTest = AsIn UppercaseLetter}]}

>>> notAsIn LowercaseLetter :: TokenClass Char
TokenClass {oneOfTokens = fromList "", orTokenTests = fromList [TokenTest {notOneOfTokens = fromList "", andCategoryTest = NotAsIn (fromList [LowercaseLetter])}]}

>>> oneOf "ab" >|< notOneOf "xy" :: TokenClass Char
TokenClass {oneOfTokens = fromList "ab", orTokenTests = fromList [TokenTest {notOneOfTokens = fromList "xy", andCategoryTest = NotAsIn (fromList [])}]}

>>> notOneOf "ab" >&< asIn LowercaseLetter :: TokenClass Char
TokenClass {oneOfTokens = fromList "", orTokenTests = fromList [TokenTest {notOneOfTokens = fromList "ab", andCategoryTest = AsIn LowercaseLetter}]}

t'TokenClass'es may be understood as normalizations of
`BooleanAlgebra` expressions generated by `Tokenized`
expressions.
-}
data TokenClass token = TokenClass
  { oneOfTokens :: Set token -- ^ the tokens it passes
  , orTokenTests :: Set (TokenTest token) -- ^ its tests
  }

{- | A t'TokenTest' passes a token which is not one of its
`notOneOfTokens`, and passes its `andCategoryTest`.
-}
data TokenTest token = TokenTest
  { notOneOfTokens :: Set token -- ^ the tokens it fails
  , andCategoryTest :: CategoryTest token -- ^ its test of categories
  }

{- | `CategoryTest`s for `Categorized` tokens,
taken in conjunction with a t'TokenTest''s `notOneOfTokens`.
-}
data CategoryTest token
  = AsIn (Categorize token)
  | NotAsIn (Set (Categorize token))

deriving stock instance Generic (TokenClass token)
deriving stock instance Generic (TokenTest token)
deriving stock instance Generic (CategoryTest token)
deriving stock instance
  (Categorized token, Read token, Read (Categorize token))
    => Read (TokenClass token)
deriving stock instance
  (Categorized token, Show token, Show (Categorize token))
    => Show (TokenClass token)
deriving stock instance Categorized token => Eq (TokenClass token)
deriving stock instance Categorized token => Ord (TokenClass token)
instance Categorized token => Tokenized token (TokenClass token) where
  anyToken = TokenClass Set.empty (Set.singleton passTest)
  token x = TokenClass (Set.singleton x) Set.empty
  oneOf xs = TokenClass (Set.fromList (toList xs)) Set.empty
  notOneOf xs = classOf Set.empty
    (Set.singleton (TokenTest (Set.fromList (toList xs)) (NotAsIn Set.empty)))
  asIn cat = TokenClass Set.empty
    (Set.singleton (TokenTest Set.empty (AsIn cat)))
  notAsIn cat = TokenClass Set.empty
    (Set.singleton (TokenTest Set.empty (NotAsIn (Set.singleton cat))))
  tokenClass = id
instance Categorized token => DisjunctiveMonoid (TokenClass token) where
  falseP = TokenClass Set.empty Set.empty
  TokenClass xs ts >|< TokenClass ys us =
    classOf (Set.union xs ys) (Set.union ts us)
instance Categorized token => BooleanAlgebra (TokenClass token) where
  trueP = anyToken
  notP (TokenClass xs ts) = notOneOf xs >&< allP notTest ts
    where
      notTest (TokenTest ys (AsIn cat)) = oneOf ys >|< notAsIn cat
      notTest (TokenTest ys (NotAsIn cats)) = oneOf ys >|< anyP asIn cats
  x >&< y | x == y = x
  TokenClass xs ts >&< TokenClass ys us = classOf
    ( Set.unions $ Set.intersection xs ys
      : [Set.filter (`passes` u) xs | u <- toList us]
      <> [Set.filter (`passes` t) ys | t <- toList ts] )
    ( Set.fromList
        [v | t <- toList ts, u <- toList us, Just v <- [bothTests t u]] )
deriving stock instance Categorized token => Eq (TokenTest token)
deriving stock instance Categorized token => Ord (TokenTest token)
deriving stock instance
  (Categorized token, Read token, Read (Categorize token))
    => Read (TokenTest token)
deriving stock instance
  (Categorized token, Show token, Show (Categorize token))
    => Show (TokenTest token)
deriving stock instance Categorized token => Eq (CategoryTest token)
deriving stock instance Categorized token => Ord (CategoryTest token)
deriving stock instance
  (Categorized token, Read token, Read (Categorize token))
    => Read (CategoryTest token)
deriving stock instance
  (Categorized token, Show token, Show (Categorize token))
    => Show (CategoryTest token)
instance Categorized token => Tokenized token (token -> Bool) where
  anyToken _ = True
  token = (==)
  -- Tokens are collected into a `Set` once, & tested logarithmically.
  oneOf xs = (`Set.member` members) where members = Set.fromList (toList xs)
  notOneOf xs = (`Set.notMember` members)
    where members = Set.fromList (toList xs)
  asIn = lmap categorize . (==)
  notAsIn = lmap categorize . (/=)
  tokenClass (TokenClass xs ts) x = Set.member x xs || any (passes x) ts
instance (a ~ token, b ~ token, Categorized token, Tokenized token (f token))
  => Tokenized token (Joker f a b) where
    anyToken = Joker (anyToken @token)
    token = Joker . token @token
    oneOf = Joker . oneOf @token
    notOneOf = Joker . notOneOf @token
    asIn = Joker . asIn @token
    notAsIn = Joker . notAsIn @token
    tokenClass = Joker . tokenClass @token
instance Tokenized Char (ReadP Char) where
  tokenClass = ReadP.satisfy . tokenClass
-- | A class without tokens has none to generate, which is an error.
instance (Categorized token, Bounded token, Enum token, Arbitrary token)
  => Tokenized token (Gen token) where
  tokenClass = sampleClass Gen.oneof arbitrary
-- | A class without tokens has none to draw, which is an error.
instance
  ( RandomGen g, Monad m
  , Categorized token, Bounded token, Enum token, Random token
  ) => Tokenized token (StateT g m token) where
  tokenClass = sampleClass pick (state random)
    where
      -- a random alternative; one alternative draws nothing
      pick [] = error "tokenClass: no token is in the class"
      pick [a] = a
      pick alts = do
        i <- state (randomR (0, length alts - 1))
        alts !! i

-- A token of a class, by a choice of samples & a sample of any token.
sampleClass
  :: (Categorized token, Bounded token, Enum token, Monad m)
  => ([m token] -> m token) -> m token -> TokenClass token -> m token
sampleClass choose anySample (TokenClass xs ts) = choose $
  [choose (map pure (toList xs)) | not (Set.null xs)]
  <> [retry (10000 :: Int) t | t <- toList ts, not (null (members t))]
  where
    members t = [x | x <- [minBound .. maxBound], passes x t]
    -- Few tokens pass a test which so many samples fail.
    retry 0 t = choose (map pure (members t))
    retry n t = do
      x <- anySample
      if passes x t then pure x else retry (n - 1) t

-- The test which every token passes.
passTest :: TokenTest token
passTest = TokenTest Set.empty (NotAsIn Set.empty)

-- A class, normalized: the test which every token passes is alone.
classOf
  :: Categorized token
  => Set token -> Set (TokenTest token) -> TokenClass token
classOf tokens' tests
  | Set.member passTest tests = TokenClass Set.empty (Set.singleton passTest)
  | otherwise = TokenClass tokens' tests

-- Whether a token passes a test, not being one of its tokens.
passes :: Categorized token => token -> TokenTest token -> Bool
passes x (TokenTest xs test) = Set.notMember x xs && case test of
  AsIn cat -> categorize x == cat
  NotAsIn cats -> Set.null cats || Set.notMember (categorize x) cats

-- The test which tokens pass when they pass both, if any can.
bothTests
  :: Categorized token
  => TokenTest token -> TokenTest token -> Maybe (TokenTest token)
bothTests (TokenTest xs (AsIn y)) (TokenTest ws (AsIn z))
  | y /= z = Nothing
  | otherwise = Just $ TokenTest
      (Set.filter (\x -> categorize x == y) (Set.union xs ws)) (AsIn y)
bothTests (TokenTest xs (AsIn y)) (TokenTest ws (NotAsIn zs))
  | Set.member y zs = Nothing
  | otherwise = Just $ TokenTest
      (Set.filter (\x -> categorize x == y) (Set.union xs ws)) (AsIn y)
bothTests test0 test1@(TokenTest _ (AsIn _)) = bothTests test1 test0
bothTests (TokenTest xs (NotAsIn ys)) (TokenTest ws (NotAsIn zs)) =
  let yzs = Set.union ys zs in Just $ TokenTest
    (Set.filter (\x -> Set.notMember (categorize x) yzs) (Set.union xs ws))
    (NotAsIn yzs)
