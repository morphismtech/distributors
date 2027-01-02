module Main (main) where

import Data.Foldable hiding (toList)
import Control.Lens.Grammar
import Control.Monad (when)
import Data.Function (fix)
import Data.List (genericLength)
import Test.Hspec
import Test.QuickCheck (generate)
import qualified Text.Megaparsec as M

import Examples.Arithmetic
import Examples.Chain
import Examples.Expression
import Examples.Json
import Examples.Lambda
import Examples.LenVec
import Examples.SaratiReg
import Examples.SemVer
import Examples.SExpr
import Properties.Kleene
import Properties.Varifocal

main :: IO ()
main = hspec $ do
  describe "saratiRegGrammar" $ testCfg False saratiRegExamples saratiRegGrammar
  describe "semverGrammar" $ testCfg True semverExamples semverGrammar
  describe "semverCtxGrammar" $ testCsg True semverExamples semverCtxGrammar
  describe "arithGrammar" $ testCfg True arithExamples arithGrammar
  describe "jsonGrammar" $ testCfg False jsonExamples jsonGrammar
  describe "sexprGrammar" $ testCfg True sexprExamples sexprGrammar
  describe "lambdaGrammar" $ testCfg True lambdaExamples lambdaGrammar
  describe "lenvecGrammar" $ testCsg True lenvecExamples lenvecGrammar
  describe "chainGrammar" $ testCfg True chainExamples chainGrammar
  describe "exprGrammar" $ testCfg True exprExamples exprGrammar
  describe "powGrammar" $ testCfg False powExamples powGrammar
  describe "leftGrammar" $ testCfg True leftExamples leftGrammar
  describe "parseForest" parseForestTests
  describe "Parsector try rollback" tryRollbackTests
  describe "Kleene" kleeneProperties
  describe "Varifocal" varifocalProperties

parseForestTests :: Spec
parseForestTests = do
  it "returns the concrete parse forest and prints it back" $ do
    let
      et = transducer (runGrammor arithGrammar)
      (actualForests, actualRest) = parseForest et "2*3+4;;;"
      expectedForest =
        [ ParseRule "arith"
            [ ParseRule "sum"
                [ ParseRule "product"
                    [ ParseRule "factor" [ParseRule "number" [ParseToken '2']]
                    , ParseToken '*'
                    , ParseRule "factor" [ParseRule "number" [ParseToken '3']]
                    ]
                , ParseToken '+'
                , ParseRule "product"
                    [ ParseRule "factor" [ParseRule "number" [ParseToken '4']]
                    ]
                ]
            ]
        ]
    actualForests `shouldBe` [expectedForest]
    actualRest `shouldBe` ";;;"
    printForest et expectedForest actualRest `shouldBe` Just "2*3+4;;;"
    printForest et expectedForest "" `shouldBe` Just "2*3+4"

tryRollbackTests :: Spec
tryRollbackTests = do
  it "rolls back parse stream/offset on failed try" $ do
    let actual = parsecP (try (tokens "ab")) "ax"
    parsecLooked actual `shouldBe` False
    parsecOffset actual `shouldBe` 0
    parsecStream actual `shouldBe` "ax"
    parsecResult actual `shouldBe` (Nothing :: Maybe String)
  it "rolls back unparse stream/offset on failed try" $ do
    let actual = unparsecP (try (tokens "ab")) "ax" ""
    parsecLooked actual `shouldBe` False
    parsecOffset actual `shouldBe` 0
    parsecStream actual `shouldBe` ""
    parsecResult actual `shouldBe` (Nothing :: Maybe String)
  it "is idempotent (try . try = try)" $ do
    let g :: Grammatical Char p => p String String
        g = tokens "ab"
    for_ ["ab", "ax", ""] $ \s -> do
      parsecP (try (try g)) s `shouldBe` parsecP (try g) s
      unparsecP (try (try g)) s "" `shouldBe` unparsecP (try g) s ""

testCfg
  :: (Show a, Eq a)
  => Bool -> [(a, String)] -> (forall p. Grammatical Char p => p a a) -> Spec
testCfg isLL1 examples grammar = do
  describe "examples" $ for_ examples $ \(expectedSyntax, expectedString) -> do
    testCtxGrammar isLL1 grammar (expectedSyntax, expectedString)
    it ("should match " <> expectedString <> " correctly") $ do
      let et = transducer (runGrammor grammar)
      (expectedString =~ et) `shouldBe` True
      let (forests, rest) = parseForest et expectedString
      rest `shouldBe` ""
      forests `shouldSatisfy` (not . null)
      for_ forests $ \f -> printForest et f "" `shouldBe` Just expectedString
  it ("should " <> (if isLL1 then "" else "not ") <> "be LL(1)") $
    ll1Conflicts (runGrammor grammar)
      `shouldSatisfy` (if isLL1 then null else not . null)
  describe "transducer" $ do
    it "should generate the hundred shorted valid words in a language" $ do
      generated <- generate (take 100 <$> languageSample (transducer (runGrammor grammar)))
      for_ generated $ \word -> do
        let fullParses = [() | (_, "") <- parseP grammar word]
        fullParses `shouldBe` [()]

testCsg
  :: (Show a, Eq a)
  => Bool -> [(a, String)] -> (forall p. CtxGrammatical Char p => p a a) -> Spec
testCsg isLL1 examples grammar =
  describe "examples" $ for_ examples $ testCtxGrammar isLL1 grammar

testCtxGrammar
  :: (Show a, Eq a)
  => Bool -> (forall p. CtxGrammatical Char p => p a a) -> (a, String) -> Spec
testCtxGrammar isLL1 grammar (expectedSyntax, expectedString) = do
  it ("should parseP from " <> expectedString <> " correctly") $ do
    let actualSyntax = [parsed | (parsed, "") <- parseP grammar expectedString]
    actualSyntax `shouldBe` [expectedSyntax]
  it ("should unparseP to " <> expectedString <> " correctly") $ do
    let actualString = unparseP grammar expectedSyntax ""
    actualString `shouldBe` Just expectedString
  it ("should printP to " <> expectedString <> " correctly") $ do
    let actualString = ($ "") <$> printP grammar expectedSyntax
    actualString `shouldBe` Just expectedString
  when isLL1 $ do
    it ("should parsecP from " <> expectedString <> " correctly") $ do
      let actualSyntax = parsecP grammar expectedString
      let expectedLength = genericLength expectedString
      let actualLooked = parsecLooked actualSyntax
      let actualFailure  = parsecFailure  actualSyntax
      actualSyntax `shouldBe`
        (ParsecState actualLooked expectedLength "" actualFailure [] (Just expectedSyntax))
    it ("should unparsecP to " <> expectedString <> " correctly") $ do
      let actualString = unparsecP grammar expectedSyntax ""
      let expectedLength = genericLength expectedString
      let actualLooked = parsecLooked actualString
      let actualFailure  = parsecFailure  actualString
      actualString `shouldBe`
        (ParsecState actualLooked expectedLength expectedString actualFailure [] (Just expectedSyntax))
    it ("should parse with megaparsec to " <> expectedString <> " correctly") $ do
      let megaparsec = unwrapMega (runJoker grammar)
      let actualSyntax = M.parse megaparsec "<megaparsec>" expectedString
      actualSyntax `shouldBe` Right expectedSyntax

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
  asIn cat = WrapMega $ M.label ("in category " ++ show cat)
    (M.satisfy (tokenClass (asIn cat)))
  notAsIn cat = WrapMega $ M.label ("not in category " ++ show cat)
    (M.satisfy (tokenClass (notAsIn cat)))
  tokenClass cls = WrapMega $ M.label (show cls) (M.satisfy (tokenClass cls))
instance BackusNaurForm (WrapMega a) where
  rule lbl (WrapMega p) = WrapMega (M.label lbl p)
  ruleRec lbl = rule lbl . fix
instance Filterable WrapMega where
  catMaybes m = m >>= maybe (fail "unrestricted filtration") pure
instance Tried (WrapMega a) where
  try (WrapMega p) = WrapMega (M.try p)
