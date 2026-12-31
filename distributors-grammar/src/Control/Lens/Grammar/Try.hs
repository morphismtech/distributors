{-|
Module      : Control.Lens.Grammar.Try
Description : backtracking
Copyright   : (C) 2026 - Eitan Chatav
License     : BSD-style (see the file LICENSE)
Maintainer  : Eitan Chatav <eitan.chatav@gmail.com>
Stability   : provisional
Portability : non-portable
-}

module Control.Lens.Grammar.Try
  ( -- * Tried
    Tried (..)
  ) where

import Data.Bifunctor.Joker
import Text.ParserCombinators.ReadP (ReadP)

{- | `Tried` provides `try` for backtracking on failure
in predictive parsers such as
t'Data.Profunctor.Grammar.Parsector.Parsector'.

For non-predictive backends and static grammars, `try` is `id` by default.

`Tried` isn't part of `Control.Lens.Grammar.Grammatical`
or `Control.Lens.Grammar.CtxGrammatical`:
a grammar which backtracks adds @forall x y. Tried (p x y)@
to its constraints.

`try` should be idempotent.

> prop> try . try = try
-}
class Tried p where
  try :: p -> p
  try = id

instance Tried (f b) => Tried (Joker f a b) where
  try = Joker . try . runJoker
instance Tried (ReadP a)

