{-# LANGUAGE OverloadedStrings #-}

module Properties.TypeScript (typeScriptSpec) where

import Control.Lens.Grammar
  ( LL1Conflict (..), LL1ConflictSort (..), ParsecState (..)
  , ll1Conflicts, manyP, parsecP, runGrammor, token, unparsecP
  )
import Control.Lens.Grammar.TypeScript
import Data.Foldable (toList)
import Data.Sequence qualified as Seq
import Test.Hspec

typeScriptSpec :: Spec
typeScriptSpec = describe "tsGrammar" $ do
  it "parses a declaration file as its canonical print parses" $ do
    fixture <- readFile "test/Properties/fixture.d.ts"
    golden <- readFile "test/Properties/fixture.golden.d.ts"
    let parsed = declarations fixture
    parsed `shouldSatisfy` (/= Nothing)
    parsed `shouldBe` declarations golden
  it "prints a declaration file canonically" $ do
    golden <- readFile "test/Properties/fixture.golden.d.ts"
    fmap source (declarations golden) `shouldBe` Just golden
  it "locates failures" $
    parsecOffset (parsecP tsGrammar (tokens "interface A { a: number; b: }"))
      `shouldBe` 9
  it "is LL(1) across token streams except for 2-token */ lookahead" $
    map (\c -> (conflictSort c, conflictTokens c))
      (ll1Conflicts (runGrammor (manyP tsTokenGrammar)))
      `shouldBe` [(LL1FirstFollow, token '*')]
  it "enforces maximal-munch token boundaries and block comments on print" $ do
    let
      printTokens ts =
        parsecResult (unparsecP tsTokensGrammar ts ("" :: String))
    -- Adjacent tokens that would merge on re-lexing fail to print
    printTokens [TsToken Identifier "foo", TsToken Identifier "bar"]
      `shouldBe` Nothing
    printTokens [TsToken EqualsToken "=", TsToken GreaterThanToken ">"]
      `shouldBe` Nothing
    printTokens [TsToken DotToken ".", TsToken DotToken "."]
      `shouldBe` Nothing
    printTokens
      [TsToken SingleLineCommentTrivia "// hi", TsToken Identifier "x"]
      `shouldBe` Nothing
    printTokens [TsToken MultiLineCommentTrivia "/* a */ b */"]
      `shouldBe` Nothing
    -- Properly separated tokens and block comments with '*' round-trip
    let
      spaced =
        [ TsToken MultiLineCommentTrivia "/* * a * */"
        , TsToken Identifier "foo"
        , TsToken WhitespaceTrivia " "
        , TsToken Identifier "bar"
        ]
      printed = unparsecP tsTokensGrammar spaced ("" :: String)
    parsecResult printed `shouldSatisfy` (/= Nothing)
    parsecStream printed `shouldBe` "/* * a * */foo bar"
    tokens "/* * a * */foo bar"
      `shouldBe` [TsToken Identifier "foo", TsToken Identifier "bar"]

-- | Tokens, scanned without their trivia.
tokens :: String -> [TsToken]
tokens = concat . parsecResult . parsecP tsTokensGrammar

-- | Declarations, parsed from all of their tokens.
declarations :: String -> Maybe [TsDeclaration]
declarations text = case parsecP tsGrammar (tokens text) of
  parsed | null (parsecStream parsed) -> parsecResult parsed
  _ -> Nothing

-- | Print declarations, as tokens & characters, into sequences.
source :: [TsDeclaration] -> String
source decls = toList $ parsecStream $ unparsecP tsTokensGrammar
  (toList (parsecStream (unparsecP tsGrammar decls (Seq.empty @TsToken))))
  (Seq.empty @Char)
