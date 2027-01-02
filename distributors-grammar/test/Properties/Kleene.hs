{-# LANGUAGE CPP #-}
{-# OPTIONS_GHC -Wno-orphans #-}
module Properties.Kleene (kleeneProperties) where

import Control.Exception (evaluate)
import Control.Lens.Grammar
import Control.Monad (replicateM)
import Control.Monad.State (evalState)
import Data.Char (isControl, isSpace, toUpper)
import Data.Foldable (for_)
import Data.Int (Int8)
import Data.List (inits, tails)
import Data.Maybe (isNothing)
import qualified Data.Sequence as Seq
import qualified Data.Set as Set
import Data.String (fromString)
import Data.Void (Void, vacuous)
import GHC.Exts (fromList, toList)
import qualified Numeric
import System.Random (mkStdGen)
import System.Timeout (timeout)
import Test.Hspec
import Test.Hspec.QuickCheck (modifyMaxSize, modifyMaxSuccess, prop)
import Test.QuickCheck
import Text.ParserCombinators.ReadP (ReadP, readP_to_S)

#if !MIN_VERSION_QuickCheck(2,17,0)
import Data.Char (GeneralCategory)

-- | QuickCheck 2.17's instance, for earlier versions.
instance Arbitrary GeneralCategory where
  arbitrary = arbitraryBoundedEnum
  shrink = shrinkBoundedEnum
#endif

instance Arbitrary (TokenClass Char) where
  arbitrary = sized go
    where
      go 0 = frequency
        [ (1, pure falseP)
        , (1, pure trueP)
        , (4, oneOf <$> (arbitrary :: Gen [Char]))
        , (4, notOneOf <$> (arbitrary :: Gen [Char]))
        , (3, asIn <$> arbitrary)
        , (3, notAsIn <$> arbitrary)
        ]
      go n = frequency
        [ (2, go 0)
        , (2, (>|<) <$> go (n `div` 2) <*> go (n `div` 2))
        , (2, (>&<) <$> go (n `div` 2) <*> go (n `div` 2))
        , (1, notP <$> go (n - 1))
        ]

instance Arbitrary (RegEx Char Void) where
  arbitrary = sized go
    where
      go 0 = frequency
        [ (1, pure (falseP :: RegEx Char Void))
        , (1, pure (mempty :: RegEx Char Void))
        , (6, tokenClass <$> (arbitrary :: Gen (TokenClass Char)))
        ]
      go n = frequency
        [ (2, go 0)
        , (2, (<>) <$> go (n `div` 2) <*> go (n `div` 2))
        , (2, (>|<) <$> go (n `div` 2) <*> go (n `div` 2))
        , (1, starK <$> go (n - 1))
        , (1, plusK <$> go (n - 1))
        , (1, optK <$> go (n - 1))
        , (1, do
            lo <- choose (0, 3)
            hi <- elements [Nothing, Just lo, Just (lo + 1), Just (lo + 2)]
            quantK lo hi <$> go (n - 1))
        , (1, notFollowedBy <$> go (n `div` 2))
        ]

-- | Regular expressions over two tokens, so that items repeat,
-- & sequences often begin with nullable items.
twoTokenRegEx :: Gen (RegEx Char String)
twoTokenRegEx = vacuous <$> twoTokenRegExVoid

twoTokenRegExVoid :: Gen (RegEx Char Void)
twoTokenRegExVoid = sized go
  where
    go 0 = elements [token 'a', token 'b']
    go n = frequency
      [ (1, go 0)
      , (3, (<>) <$> go (n `div` 2) <*> go (n `div` 2))
      , (1, (>|<) <$> go (n `div` 2) <*> go (n `div` 2))
      , (2, starK <$> go (n `div` 2))
      , (1, plusK <$> go (n `div` 2))
      , (2, optK <$> go (n `div` 2))
      , (1, do
          lo <- choose (0, 3)
          hi <- elements [Nothing, Just lo, Just (lo + 1), Just (lo + 2)]
          quantK lo hi <$> go (n `div` 2))
      , (1, notFollowedBy <$> go (n `div` 2))
      ]

-- | Patterns whose derivatives solve equations of their rules.
derivativePatterns :: [String]
derivativePatterns =
  [ "a?b"
  , "(a?b?)*a"
  , "(a|b?)(a|b?)(a|b?)?a"
  -- negative lookahead, nested lookahead & quantified lookahead
  , "(?!a)[ab]"
  , "((?!a)|b){2}a"
  , "(?!(?!ab))[ab]{2}"
  , "(?!a(?!b))[ab]{2}"
  -- right, middle, left & hidden left recursion
  , "\\q{s}\n{s} = a\\q{s}|b"
  , "\\q{s}\n{s} = a\\q{s}b|"
  , "\\q{s}\n{s} = \\q{s}a|b"
  , "\\q{s}\n{s} = a?\\q{s}a|b"
  -- lookahead inside recursive and nullable-like rules
  , "\\q{n}b\n{n} = (?!b)"
  , "\\q{n}\\q{n}b\n{n} = (?!a)"
  , "\\q{s}\n{s} = (?!b)a\\q{s}|b"
  , "\\q{s}\n{s} = (?!a)\\q{s}|b"
  , "\\q{s}\n{s} = a\\q{n}b\n{n} = (?!a)"
  -- itself, ambiguous & mutual left recursion
  , "\\q{s}\n{s} = \\q{s}|b"
  , "\\q{s}\n{s} = \\q{s}\\q{s}|a|"
  , "\\q{s}\n{s} = \\q{t}a|b\n{t} = \\q{s}b|a"
  ]

kleeneProperties :: Spec
kleeneProperties = do
  -- Small regular expressions, since `ReadP` backtracks exponentially.
  describe "Read & Show, as of strings" $ modifyMaxSize (const 8) $ do
    prop "read . show = id for SaratiReg" $ \(x :: RegEx Char Void) ->
      let r = reparsed (SaratiReg x) in read (show r) === r
    prop "reads a SaratiReg within a list & a Maybe" $ \(x :: RegEx Char Void) ->
      let r = reparsed (SaratiReg x)
      in read (show [r, r]) === [r, r] .&&. read (show (Just r)) === Just r
    prop "reads a SaratiReg, leaving the rest" $ \(x :: RegEx Char Void) ->
      let r = reparsed (SaratiReg x)
      in reads (show r <> " rest") === [(r, " rest")]
    it "read . show = id for Sarati" $ do
      let bnf = fromString "\\q{a}|b*\n{a} = a" :: Sarati
      read (show bnf) `shouldBe` bnf
      read (show [bnf]) `shouldBe` [bnf]
  describe "SaratiReg escapes control characters" $ do
    let
      controls = [c | c <- ['\NUL' .. '\x9F'], isControl c]
      followers = ['A' .. 'Z'] <> ['a' .. 'z'] <> ['0' .. '9'] <> "{}"
    it "by letter if common, & otherwise in hex" $
      toList (SaratiReg (terminal "\t\n\x88")) `shouldBe` "\\t\\n\\x{88}"
    it "reads common ones in hex too" $
      fromString "\\x{9}\\x{a}" `shouldBe` SaratiReg (terminal "\t\n")
    it "round trip, alone & before letters, digits & braces" $
      for_ controls $ \c -> for_ ("" : map pure followers) $ \rest ->
        let r = SaratiReg (terminal (c : rest)) in reparsed r `shouldBe` r
  describe "KleeneStarAlgebra" $ do
    prop "starK x = optK (plusK x)" $ \(x :: RegEx Char Void) ->
      starK x == optK (plusK x)
    prop "plusK x = x <> starK x" $ \(x :: RegEx Char Void) ->
      plusK x == x <> starK x
    prop "optK x = mempty >|< x" $ \(x :: RegEx Char Void) ->
      optK x == (mempty >|< x)
    prop "quantK 0 Nothing = starK" $ \(x :: RegEx Char Void) ->
      quantK 0 Nothing x === starK x
    prop "quantK 1 Nothing = plusK" $ \(x :: RegEx Char Void) ->
      quantK 1 Nothing x === plusK x
    prop "quantK 0 (Just 1) = optK" $ \(x :: RegEx Char Void) ->
      quantK 0 (Just 1) x === optK x
    prop "quantK 0 (Just 0) = mempty" $ \(x :: RegEx Char Void) ->
      quantK 0 (Just 0) x === mempty
    prop "quantK 1 (Just 1) = id" $ \(x :: RegEx Char Void) ->
      quantK 1 (Just 1) x === x
    prop "quantK lo (Just hi) = falseP when lo > hi" $
      \(x :: RegEx Char Void) ->
        forAll (choose (1, 5)) $ \lo ->
          forAll (choose (0, lo - 1)) $ \hi ->
            quantK lo (Just hi) x === falseP
    prop "x >|< x = x" $ \(x :: RegEx Char Void) ->
      (x >|< x) == x
    prop "falseP >|< x = x" $ \(x :: RegEx Char Void) ->
      (falseP >|< x) == x
    prop "x >|< falseP = x" $ \(x :: RegEx Char Void) ->
      (x >|< falseP) == x
    prop "x >|< mempty = optK x" $ \(x :: RegEx Char Void) ->
      (x >|< mempty) == optK x
    prop "falseP <> x = falseP" $ \(x :: RegEx Char Void) ->
      (falseP <> x) == falseP
    prop "x <> falseP = falseP" $ \(x :: RegEx Char Void) ->
      (x <> falseP) == falseP
    prop "mempty <> x = x" $ \(x :: RegEx Char Void) ->
      (mempty <> x) == x
    prop "x <> mempty = x" $ \(x :: RegEx Char Void) ->
      (x <> mempty) == x
    prop "(x <> y) <> z = x <> (y <> z)" $ \(x :: RegEx Char Void) y z ->
      (x <> y) <> z === x <> (y <> z)
    -- Not up to `==`, as regrouping can change which repetition absorbs
    -- an item: (a* <> a) <> b+(ab+)* is a+b+(ab+)*, but
    -- a* <> (a <> b+(ab+)*) is a*(ab+)+.
    prop "(x <> y) <> z = x <> (y <> z), over two tokens, up to matching" $
      forAll twoTokenRegEx $ \x -> forAll twoTokenRegEx $ \y ->
        forAll twoTokenRegEx $ \z -> conjoin
          [ counterexample w
              ((w =~ ((x <> y) <> z)) === (w =~ (x <> (y <> z))))
          | n <- [0 .. 6 :: Int], w <- replicateM n "ab" ]
    it "x <> starK x = plusK x, after & before other items" $
      toList (SaratiReg (terminal "xyab" <> starK (terminal "ab") <> terminal "z"))
        `shouldBe` "xy(ab)+z"
    -- Within a time limit, as building them took quartic time.
    it "builds long sequences promptly" $ once $ within 5000000 $
      let long = take 2000 (cycle ['a' .. 'z'])
      in conjoin
        [ toList (SaratiReg (terminal long)) === long
        , toList (SaratiReg (foldMap token long)) === long
        , toList (fromString long :: SaratiReg) === long
        ]
    prop "(x >|< y) >|< z = x >|< (y >|< z)" $ \(x :: RegEx Char Void) y z ->
      ((x >|< y) >|< z) === (x >|< (y >|< z))
    prop "TokenClass: (x >|< y) >|< z = x >|< (y >|< z)" $
      \(x :: TokenClass Char) y z ->
        ((x >|< y) >|< z) === (x >|< (y >|< z))
  describe "quantK, up to matching" $ modifyMaxSize (const 6) $ do
    let
      matchesAs :: RegEx Char String -> RegEx Char String -> Property
      matchesAs x y = conjoin
        [ counterexample w ((w =~ x) === (w =~ y))
        | n <- [0 .. 4], w <- replicateM n "ab" ]
      bounds = do
        lo <- choose (0, 3)
        hi <- elements [Nothing, Just lo, Just (lo + 1), Just (lo + 2)]
        pure (lo, hi)
      -- no times without a bound is no times
      times (Just 0) _ = Just 0
      times _ (Just 0) = Just 0
      times b d = (*) <$> b <*> d
    prop "quantK n (Just n) x = mconcat (replicate n x)" $
      forAll twoTokenRegEx $ \x -> forAll (choose (0, 4)) $ \n ->
        quantK n (Just n) x `matchesAs` mconcat (replicate n x)
    prop "quantK (n + 1) hi x = x <> quantK n (subtract 1 <$> hi) x" $
      forAll twoTokenRegEx $ \x -> forAll bounds $ \(n, hi) ->
        quantK (n + 1) hi x `matchesAs` (x <> quantK n (subtract 1 <$> hi) x)
    prop "quantK a b x <> quantK c d x = quantK (a + c) (b + d) x" $
      forAll twoTokenRegEx $ \x ->
        forAll bounds $ \(a, b) -> forAll bounds $ \(c, d) ->
          (quantK a b x <> quantK c d x)
            `matchesAs` quantK (a + c) ((+) <$> b <*> d) x
    prop "quantK a b (quantK c d x) = quantK (a * c) (b * d) x, in between" $
      forAll twoTokenRegEx $ \x ->
        forAll bounds $ \(a, b) -> forAll bounds $ \(c, d) ->
          c <= 1 || b == Just a || (a > 0 && isNothing d) ==>
            quantK a b (quantK c d x) `matchesAs` quantK (a * c) (times b d) x
  describe "languageSample" $ do
    let
      machine :: String -> Transducer Char
      machine = transducer . runSarati . fromString
      noSeparator = "[^\\x{2028}\\p{Zl}]"
      noCategory = toList (SaratiReg (tokenClass (allP notAsIn [minBound ..])))
      -- Within a time limit, as sampling a class without tokens hung.
      samples pattern matches = it (show pattern) $ once $ within 5000000 $
        forAll (languageSample (machine pattern)) matches
          .&&. matches (evalState (languageSample (machine pattern)) (mkStdGen 1))
    describe "has no words by a class without tokens, or by endless rules" $ do
      for_ [noSeparator, noCategory, "a*" <> noSeparator, "\\q{s}\n{s} = a\\q{s}"] $
        \pattern -> samples pattern (=== [])
      for_ ["b|" <> noSeparator, "b|a+" <> noSeparator] $
        \pattern -> samples pattern (=== ["b"])
    describe "samples rare categories" $ do
      samples "\\p{Zl}" (=== ["\x2028"])
      samples "\\p{Cs}" (\ws -> map (map categorize) ws === [[Surrogate]])
  describe "Prismoids act on KleeneStarAlgebras, by Grammor" $ do
    let grammor = Grammor :: RegEx Char Void -> Grammor (RegEx Char Void) Char Char
    prop "mapPrismoid (atLeast 1) (Grammor x) = Grammor (plusK x)" $ \(x :: RegEx Char Void) ->
      runGrammor (mapPrismoid (atLeast 1) (grammor x)) == plusK x
    prop "mapPrismoid several (Grammor x) = Grammor (starK x)" $ \(x :: RegEx Char Void) ->
      runGrammor (mapPrismoid several (grammor x)) == starK x
    prop "mapPrismoid (opted def) (Grammor x) = Grammor (optK x)" $ \(x :: RegEx Char Void) ->
      runGrammor (mapPrismoid (opted (only 'a')) (grammor x)) == optK x
    prop "mapPrismoid (quantified lo hi) (Grammor x) = Grammor (quantK lo hi x)" $
      \(x :: RegEx Char Void) ->
        forAll (choose (0, 4)) $ \lo ->
          forAll (elements [Nothing, Just 0, Just 2, Just 4]) $ \hi ->
            runGrammor (mapPrismoid (quantified lo hi) (grammor x)) === quantK lo hi x
  describe "manyTillP & sepBy at Grammor" $ do
    prop "sepBy sep (several . several) is finite at Grammor" $ \(x :: RegEx Char Void) ->
      let sep = Grammor (token ',') :: Grammor (RegEx Char Void) () ()
          r = runGrammor (sepBy sep (several . several) (Grammor x :: Grammor (RegEx Char Void) Char Char))
      in r == r
    prop "mapPrismoid skippedMany x = starK x, by Grammor" $ \(x :: RegEx Char Void) ->
      runGrammor (mapPrismoid skippedMany (Grammor x :: Grammor (RegEx Char Void) Char Char) :: Grammor (RegEx Char Void) () ())
        == starK x
    prop "manyTillP x y = starK x <> y, by Grammor" $ \(x :: RegEx Char Void) y ->
      runGrammor (manyTillP (Grammor x) (Grammor y) :: Grammor (RegEx Char Void) [()] [()])
        == starK x <> y
  describe "Counted Prismoids & skippedOptional print & parse, by Printor & Parsor" $
    modifyMaxSize (const 8) $ do
      let
        printed :: Prismoid String String Char Char -> String -> Maybe String
        printed pat s = ($ "") <$> printP (mapPrismoid pat (anyToken :: Printor String Maybe Char Char)) s
        parsed :: Prismoid String String Char Char -> String -> Maybe (String, String)
        parsed pat s = parseP (mapPrismoid pat (anyToken :: Parsor String Maybe Char Char)) s
        bounded lo hi s = lo <= length s && length s <= hi
      prop "quantified lo hi prints & parses exactly lo to hi tokens" $
        \(s :: String) -> forAll (choose (0, 4)) $ \lo -> forAll (choose (0, 4)) $ \hi ->
          printed (quantified lo (Just hi)) s === (if bounded lo hi s then Just s else Nothing)
            .&&. (if bounded lo hi s then parsed (quantified lo (Just hi)) s === Just (s, "") else property True)
      prop "atMost n prints & parses at most n tokens" $
        \(s :: String) -> forAll (choose (0, 4)) $ \n ->
          printed (atMost n) s === (if length s <= n then Just s else Nothing)
            .&&. parsed (atMost n) s === Just (splitAt n s)
      prop "atLeast n prints & parses at least n tokens" $
        \(s :: String) -> forAll (choose (0, 4)) $ \n ->
          printed (atLeast n) s === (if length s >= n then Just s else Nothing)
            .&&. parsed (atLeast n) s === (if length s >= n then Just (s, "") else Nothing)
      it "skippedOptional prints nothing, & parses one or none" $ do
        let comma = token ',' :: Printor String Maybe Char Char
            comma' = token ',' :: Parsor String Maybe Char Char
        (($ "") <$> printP (mapPrismoid skippedOptional comma) ()) `shouldBe` Just ""
        parseP (mapPrismoid skippedOptional comma') "," `shouldBe` Just ((), "")
        parseP (mapPrismoid skippedOptional comma') "" `shouldBe` Just ((), "")
        parseP (mapPrismoid skippedOptional comma') "x" `shouldBe` Just ((), "x")
  describe "Tokenized" $ do
    it "falseP = tokenClass falseP" $
      (falseP :: RegEx Char Void) `shouldBe` tokenClass falseP
    prop "tokenClass x >|< tokenClass y = tokenClass (x >|< y)" $
      \(x :: TokenClass Char) (y :: TokenClass Char) ->
        ((tokenClass x :: RegEx Char Void) >|< tokenClass y)
          == tokenClass (x >|< y)
  describe "Tokenized RegEx" $ do
    it "anyToken = tokenClass anyToken" $
      (anyToken :: RegEx Char Void) `shouldBe` tokenClass anyToken
    prop "token c = tokenClass (token c)" $
      \(c :: Char) ->
        (token c :: RegEx Char Void) == tokenClass (token c)
    prop "oneOf cs = tokenClass (oneOf cs)" $
      \(cs :: [Char]) ->
        (oneOf cs :: RegEx Char Void) == tokenClass (oneOf cs)
    prop "notOneOf cs = tokenClass (notOneOf cs)" $
      \(cs :: [Char]) ->
        (notOneOf cs :: RegEx Char Void) == tokenClass (notOneOf cs)
    prop "asIn cat = tokenClass (asIn cat)" $
      \(cat :: GeneralCategory) ->
        (asIn cat :: RegEx Char Void) == tokenClass (asIn cat)
    prop "notAsIn cat = tokenClass (notAsIn cat)" $
      \(cat :: GeneralCategory) ->
        (notAsIn cat :: RegEx Char Void) == tokenClass (notAsIn cat)
    it "matching agrees with lifted Bnf on examples" $ do
      let
        cases =
          [ ("", mempty :: RegEx Char String)
          , ("a", token 'a')
          , ("b", token 'a')
          , ("ab", token 'a' <> token 'b')
          , ("a", token 'a' >|< token 'b')
          , ("bbb", starK (token 'b'))
          , ("bbb", plusK (token 'b'))
          , ("", optK (token 'b'))
          , ("x", oneOf "xyz")
          , ("x", notOneOf "abc")
          , ("A", asIn UppercaseLetter)
          , ("a", notAsIn UppercaseLetter)
          , ("abbb", token 'a' <> starK (token 'b'))
          , ("cat", terminal "cat" >|< terminal "dog")
          , ("aa", quantK 2 (Just 3) (token 'a'))
          , ("aaa", quantK 2 (Just 3) (token 'a'))
          , ("aaaa", quantK 2 (Just 3) (token 'a'))
          ]
      for_ cases $ \(word, rex) ->
        (word =~ rex) `shouldBe` (word =~ Sarati (pure rex))
  describe "Bnf" $
    it "combines rules by their names, of any ordered type" $ do
      let
        ruled n = Bnf (NonTerminal n) (fromList [(n, token 'a'), (0, token 'b')])
          :: Bnf Int (RegEx Char Int) (RegEx Char Int)
      ruled 1 >|< ruled 2 `shouldBe` Bnf
        (NonTerminal 1 >|< NonTerminal 2)
        (fromList [(0, token 'b'), (1, token 'a'), (2, token 'a')])
      ruled 1 <> ruled 0 `shouldBe` Bnf
        (NonTerminal 1 <> NonTerminal 0)
        (fromList [(0, token 'b'), (1, token 'a')])
  describe "diffB, the Brzozowski derivative" $ do
    it "a?b by b matches the empty word, not a" $ do
      let aOptB = pure (optK (token 'a') <> token 'b' :: RegEx Char String)
      ("" =~ diffB "b" aOptB) `shouldBe` True
      ("a" =~ diffB "b" aOptB) `shouldBe` False
    modifyMaxSize (const 6) $ modifyMaxSuccess (const 500) $
      prop "w =~ diffB [c] x = (c : w) =~ x, over two tokens" $
        forAll twoTokenRegEx $ \x -> forAll (elements "ab") $ \c ->
          conjoin
            [ counterexample (c : w)
                ((w =~ diffB [c] (pure x)) === ((c : w) =~ x))
            | n <- [0 .. 4], w <- replicateM n "ab" ]
    -- Within a time limit, as left recursion hung.
    describe "matches suffixes as the pattern matches words" $
      for_ derivativePatterns $ \pattern -> it (show pattern) $
        once $ within 5000000 $
          let bnf = runSarati (fromString pattern)
          in conjoin
            [ counterexample (show (prefix, suffix))
                ((suffix =~ diffB prefix bnf) === (word =~ bnf))
            | n <- [0 .. 4], word <- replicateM n "ab"
            , (prefix, suffix) <- zip (inits word) (tails word) ]
  describe "BooleanAlgebra TokenClass" $ do
    it "trueP = anyToken" $
      (trueP :: TokenClass Char) `shouldBe` anyToken
    it "trueP = notOneOf []" $
      (trueP :: TokenClass Char) `shouldBe` notOneOf []
    it "falseP = oneOf []" $
      (falseP :: TokenClass Char) `shouldBe` oneOf []
    prop "notP . oneOf = notOneOf" $
      \(cs :: [Char]) ->
        notP (oneOf cs :: TokenClass Char) == notOneOf cs
    prop "notP . notOneOf = oneOf" $
      \(cs :: [Char]) ->
        notP (notOneOf cs :: TokenClass Char) == oneOf cs
    prop "notP . asIn = notAsIn" $
      \(cat :: GeneralCategory) ->
        notP (asIn cat :: TokenClass Char) == notAsIn cat
    prop "notP . notAsIn = asIn" $
      \(cat :: GeneralCategory) ->
        notP (notAsIn cat :: TokenClass Char) == asIn cat
    prop "x >|< x = x" $ \(x :: TokenClass Char) ->
      (x >|< x) == x
    prop "x >&< x = x" $ \(x :: TokenClass Char) ->
      (x >&< x) == x
  describe "SaratiChar" $ modifyMaxSize (const 8) $ do
    prop "read . show = id" $ \(cls :: TokenClass Char) ->
      let sc = SaratiChar cls
      in read (show sc) === sc
    prop "fromList . toList = id" $ \(cls :: TokenClass Char) ->
      let sc = SaratiChar cls
      in fromList (toList sc) === sc
    prop "BooleanAlgebra laws hold up to (=~)" $
      \(x :: TokenClass Char) (y :: TokenClass Char) (z :: TokenClass Char) (c :: Char) ->
        let
          sx = SaratiChar x
          sy = SaratiChar y
          sz = SaratiChar z
        in conjoin
          [ (c =~ (sx >|< sy)) === (c =~ (sy >|< sx))
          , (c =~ (sx >&< sy)) === (c =~ (sy >&< sx))
          , (c =~ (sx >&< (sy >|< sz))) === (c =~ ((sx >&< sy) >|< (sx >&< sz)))
          , (c =~ (sx >|< notP sx)) === True
          , (c =~ (sx >&< notP sx)) === False
          , (c =~ notP (notP sx)) === (c =~ sx)
          , (c =~ notP (sx >|< sy)) === (c =~ (notP sx >&< notP sy))
          ]
  describe "Sarati 1.0 conformance" $ do
    let
      parsesFull :: Parsor String [] a a -> String -> [a]
      parsesFull g s = [x | (x, "") <- parseP g s]
      accepts :: Parsor String [] a a -> String -> Expectation
      accepts g s = length (parsesFull g s) `shouldBe` 1
      rejects :: (Show a, Eq a) => Parsor String [] a a -> String -> Expectation
      rejects g s = parsesFull g s `shouldBe` []
    it "self-hosts SaratiChar, SaratiReg, and Sarati grammars" $ do
      let
        selfCfg = runGrammor saratiGrammar :: Sarati
        ccText = toList (runGrammor saratiCharGrammar :: Sarati)
        rgText = toList (runGrammor saratiRegGrammar :: Sarati)
        cfgText = toList selfCfg
      for_ [ccText, rgText, cfgText] $ \doc -> do
        (doc =~ selfCfg) `shouldBe` True
        accepts saratiGrammar doc
        toList (fromString doc :: Sarati) `shouldBe` doc
    it "handles general \\x{H} escapes over 0x0..0x10FFFF" $ do
      let
        boundary =
          [ '\NUL', '\x1', '\x10', '\x1b', 'a', '\x3bb'
          , '\x2028', '\x2029', '\x200b', '\x202e'
          , '\xD800', '\xDFFF', '\xFFFF', '\x10000', '\x10FFFF'
          ]
      for_ boundary $ \c -> do
        let r = SaratiReg (token c)
        reparsed r `shouldBe` r
      fromString "\\x{0}\\x{000}\\x{0061}\\x{3BB}\\x{10FFFF}"
        `shouldBe` SaratiReg (terminal "\NUL\NULa\x3bb\x10FFFF")
      toList (SaratiReg (terminal "\x2028\x202e\xd800"))
        `shouldBe` "\\x{2028}\\x{202e}\\x{d800}"
      for_ ["\\x{}", "\\x{110000}", "\\x{200000}", "\\x{10ffff0}", "\\x{g}"] $
        rejects saratiRegGrammar
    it "normalizes quantifiers and rejects stacked unparenthesized ones" $ do
      toList (fromString "a{0}" :: SaratiReg) `shouldBe` ""
      toList (fromString "a{1}" :: SaratiReg) `shouldBe` "a"
      toList (fromString "a{3,2}" :: SaratiReg) `shouldBe` "[]"
      toList (fromString "a{03}" :: SaratiReg) `shouldBe` "a{3}"
      toList (fromString "a{0,1}" :: SaratiReg) `shouldBe` "a?"
      toList (fromString "a{0,}" :: SaratiReg) `shouldBe` "a*"
      toList (fromString "a{1,}" :: SaratiReg) `shouldBe` "a+"
      toList (fromString "(a+)*" :: SaratiReg) `shouldBe` "(a+)*"
      for_ ["a*+", "a??", "a{2}*"] $ rejects saratiRegGrammar
    it "reads counts up to 1000, & rejects those above" $ do
      for_ [0 .. 1010 :: Int] $ \n ->
        parsesFull saratiRegGrammar ("a{" <> show n <> "}")
          `shouldBe` [SaratiReg (quantK n (Just n) (token 'a')) | n <= 1000]
      for_ ["a{000}", "a{0001000}", "a{0,1000}", "a{1000,}", "a{1000,0}"] $ \s -> do
        accepts saratiRegGrammar s
        accepts saratiGrammar s
      for_
        [ "a{01001}", "a{2,1001}", "a{1001,}", "a{1001,2}", "a{10000}"
        , "a{18446744073709551617}", "a{2,18446744073709551617}"
        , "a{18446744073709551617,18446744073709551616}"
        ] $ \s -> do
          rejects saratiRegGrammar s
          rejects saratiGrammar s
    it "prints counts above 1000 by those it reads" $ do
      let
        counted lo hi = SaratiReg (quantK lo hi (token 'a'))
      toList (counted 1000 (Just 1000)) `shouldBe` "a{1000}"
      toList (counted 2500 (Just 2500)) `shouldBe` "(a{1000}){2}a{500}"
      toList (counted 2500 Nothing) `shouldBe` "(a{1000}){2}a{500}a*"
      toList (counted 0 (Just 2500)) `shouldBe` "(a{0,1000}){2}a{0,500}"
      toList (counted 1000 (Just 1001)) `shouldBe` "a{1000}a?"
      toList (counted 2000001 (Just 2000001))
        `shouldBe` "((a{1000}){1000}){2}a"
      toList (SaratiReg (starK (quantK 1001 (Just 1001) (terminal "ab"))))
        `shouldBe` "((ab){1000}ab)*"
      for_ [1000 .. 1004] $ \n ->
        (replicate n 'a' =~ reparsed (counted 1001 (Just 1003)))
          `shouldBe` (1001 <= n && n <= 1003)
    it "accepts bare start, empty start, optional final LF, and rejects bad CFG" $ do
      let
        arith = "\\q{sum}\n{factor} = \\q{number}|\\(\\q{sum}\\)\n"
          <> "{number} = \\p{Nd}+\n{product} = \\q{factor}(\\*\\q{factor})*\n"
          <> "{sum} = \\q{product}(\\+\\q{product})*"
        emptyStart = "\n{unused} = a+"
      for_ ["", "\n", "a", "a\n", "\\q{}", "\\q{}\n{} = a", arith, arith <> "\n", emptyStart, emptyStart <> "\n"] $
        accepts saratiGrammar
      ("" =~ (fromString emptyStart :: Sarati)) `shouldBe` True
      ("a" =~ (fromString emptyStart :: Sarati)) `shouldBe` False
      ("1+2*3" =~ (fromString arith :: Sarati)) `shouldBe` True
      fromString "a\n" `shouldBe` (fromString "a" :: Sarati)
      toList (fromString "\\q{a}\n{a} = xy\n{a} = z" :: Sarati)
        `shouldBe` "\\q{a}\n{a} = xy|z"
      toList (rule "" (token 'a') :: Sarati) `shouldBe` "\\q{}\n{} = a"
      for_ ["a\n\n{b} = c", "a\n\n", "\\-", "\\.", "\x2028", "\x202e", "\xd800"] $
        rejects saratiGrammar
      rejects saratiRegGrammar "\\q{foo}"
    it "embeds SaratiChar ⊂ SaratiReg ⊂ Sarati" $ do
      let
        ccExamples =
          [ "[]", "[^]", "[aeiou]", "[^#\\$%\\P{Cc}]"
          , "\\p{Lu}|\\p{Ll}|\\p{Nd}", "[\\a\\t\\n\\x{1b}]"
          ]
        rgExamples =
          [ "[\\+-]?[0123456789]+(.[0123456789]+)?([eE][\\+-]?[0123456789]+)?"
          , "[0123456789]{1,3}(.[0123456789]{1,3}){3}"
          ]
      for_ ccExamples $ \s -> do
        accepts saratiCharGrammar s
        accepts saratiRegGrammar s
        accepts saratiGrammar s
      for_ rgExamples $ \s -> do
        accepts saratiRegGrammar s
        accepts saratiGrammar s
  describe "notFollowedBy" $ do
    let
      parsesFull :: Parsor String [] a a -> String -> [a]
      parsesFull g s = [x | (x, "") <- parseP g s]
    prop "notFollowedBy falseP = mempty & notFollowedBy mempty = falseP" $
      \(x :: RegEx Char Void) -> conjoin
        [ (notFollowedBy falseP :: RegEx Char Void) === mempty
        , (notFollowedBy mempty :: RegEx Char Void) === falseP
        , (notFollowedBy (starK x) :: RegEx Char Void) === falseP
        , (notFollowedBy (optK x) :: RegEx Char Void) === falseP
        ]
    prop "notFollowedBy (x >|< y) = notFollowedBy x <> notFollowedBy y" $
      \(x :: RegEx Char Void) (y :: RegEx Char Void) ->
        (notFollowedBy (x >|< y) :: RegEx Char Void)
          === (notFollowedBy x <> notFollowedBy y)
    prop "quantifiers on notFollowedBy normalize" $
      \(x :: RegEx Char Void) ->
        let la = notFollowedBy x :: RegEx Char Void
        in conjoin
          [ la <> la === la
          , optK la === mempty
          , starK la === mempty
          , plusK la === la
          ]
    prop "involution and nesting of notFollowedBy and followedBy" $
      \(x :: RegEx Char Void) -> conjoin
        [ (notFollowedBy (followedBy x) :: RegEx Char Void)
            === notFollowedBy x
        , (followedBy (notFollowedBy x) :: RegEx Char Void)
            === notFollowedBy x
        , (followedBy (followedBy x) :: RegEx Char Void)
            === followedBy x
        ]
    it "parses, normalizes, and forbids nonterminals inside lookaheads" $ do
      toList (fromString "(?!)" :: SaratiReg) `shouldBe` "[]"
      toList (fromString "(?![])" :: SaratiReg) `shouldBe` ""
      toList (fromString "(?=)" :: SaratiReg) `shouldBe` ""
      toList (fromString "(?=[])" :: SaratiReg) `shouldBe` "[]"
      toList (fromString "(?!a)(?!b)" :: SaratiReg) `shouldBe` "(?![ab])"
      toList (fromString "(?!a)?" :: SaratiReg) `shouldBe` ""
      toList (fromString "(?!a)*" :: SaratiReg) `shouldBe` ""
      toList (fromString "(?!a)+" :: SaratiReg) `shouldBe` "(?!a)"
      toList (fromString "(?!(?!a))" :: SaratiReg) `shouldBe` "(?=a)"
      toList (fromString "(?=a)" :: SaratiReg) `shouldBe` "(?=a)"
      toList (fromString "(?!(?=a))" :: SaratiReg) `shouldBe` "(?!a)"
      toList (fromString "(?=(?!a))" :: SaratiReg) `shouldBe` "(?!a)"
      toList (fromString "(?=(?=a))" :: SaratiReg) `shouldBe` "(?=a)"
      toList (fromString "(?![^])" :: SaratiReg) `shouldBe` "$"
      toList (fromString "$" :: SaratiReg) `shouldBe` "$"
      toList (fromString "(?=$)" :: SaratiReg) `shouldBe` "$"
      toList (fromString "(?!$)" :: SaratiReg) `shouldBe` "(?=[^])"
      toList (fromString "\\$" :: SaratiReg) `shouldBe` "\\$"
      parsesFull saratiCharGrammar "$" `shouldBe` []
      parsesFull saratiCharGrammar "\\$" `shouldBe` [SaratiChar (token '$')]
      parsesFull saratiGrammar "(?!\\q{foo})" `shouldBe` []
      parsesFull saratiGrammar "(?=\\q{foo})" `shouldBe` []
      length (parsesFull saratiGrammar "(?!(?!a))") `shouldBe` 1
      length (parsesFull saratiGrammar "(?=a)$") `shouldBe` 1
    it "matches lookaheads across Earley (=~) and parseForest" $ do
      let
        notA = fromString "(?!a)[^]" :: SaratiReg
        posAB = fromString "(?!(?!ab))[^][^]" :: SaratiReg
        nestedLa = fromString "(?!a(?!b))[ab]*" :: SaratiReg
        quantLa = fromString "((?!a)|b){2}a" :: SaratiReg
        ruleLa = fromString "\\q{n}b\n{n} = (?!b)" :: Sarati
        twiceLa = fromString "\\q{n}\\q{n}b\n{n} = (?!a)" :: Sarati
        idCfg = fromString "\\q{id}\n{id} = a+(?!a)" :: Sarati
      ("a" =~ notA) `shouldBe` False
      ("b" =~ notA) `shouldBe` True
      ("ab" =~ posAB) `shouldBe` True
      ("ac" =~ posAB) `shouldBe` False
      ("ab" =~ nestedLa) `shouldBe` True
      ("b" =~ nestedLa) `shouldBe` True
      ("" =~ nestedLa) `shouldBe` True
      ("a" =~ nestedLa) `shouldBe` False
      ("aa" =~ nestedLa) `shouldBe` False
      ("ba" =~ quantLa) `shouldBe` True
      ("a" =~ quantLa) `shouldBe` False
      ("b" =~ ruleLa) `shouldBe` False
      ("b" =~ twiceLa) `shouldBe` True
      parseForest (transducer (runSarati twiceLa)) "b" `shouldBe`
        ([[ParseRule "n" [], ParseRule "n" [], ParseToken 'b']], "")
      ("aab" =~ idCfg) `shouldBe` False
      ("aa" =~ idCfg) `shouldBe` True
      parseForest (transducer (runSarati idCfg)) "aab" `shouldBe`
        ([[ParseRule "id" [ParseToken 'a', ParseToken 'a']]], "b")
    it "enforces prefix-decided lookaheads in expectNext" $ do
      let
        notAB = transducer (runSarati (fromString "(?!a)[^]b"))
        notABc = transducer (runSarati (fromString "(?!ab)[^]c"))
        posAB = transducer (runSarati (fromString "(?!(?!a))[^]b"))
      expectNext notAB "a" `shouldBe` falseP
      expectNext notAB "b" `shouldBe` token 'b'
      expectNext notABc "a" `shouldBe` token 'c'
      expectNext posAB "a" `shouldBe` token 'b'
      expectNext posAB "b" `shouldBe` falseP
      expectNext posAB "" `shouldBe` anyToken
    it "agrees across parsecP, ReadP, and (=~)" $ do
      let
        kw
          :: ( RegGrammatical Char p
             , forall x y. (x ~ (), y ~ ()) => NotFollowed Char (p x y)
             )
          => p () ()
        kw = terminal "if" *< notFollowedBy (asIn LowercaseLetter)
      parsecResult (parsecP kw "if") `shouldBe` Just ()
      parsecStream (parsecP kw "if ") `shouldBe` " "
      parsecResult (parsecP kw "iffy") `shouldBe` Nothing
      readP_to_S (runJoker kw) "if" `shouldBe` [((), "")]
      readP_to_S (runJoker kw) "iffy" `shouldBe` []
      ("if" =~ (runGrammor kw :: SaratiReg)) `shouldBe` True
      ("iffy" =~ (runGrammor kw :: SaratiReg)) `shouldBe` False
    it "records parsecUnexpected and respects commitment in Parsector" $ do
      let
        altG
          :: ( RegGrammatical Char p
             , forall x y. (x ~ (), y ~ ()) => NotFollowed Char (p x y)
             )
          => p Char Char
        altG = (notFollowedBy (token 'a') >* token 'b') >|< token 'a'
        commitG
          :: ( RegGrammatical Char p
             , forall x y. (x ~ (), y ~ ()) => NotFollowed Char (p x y)
             )
          => p String String
        commitG = (tokens "x" *< notFollowedBy (token 'a')) >|< tokens "xa"
        bothFail
          :: ( RegGrammatical Char p
             , forall x y. (x ~ (), y ~ ()) => NotFollowed Char (p x y)
             )
          => p () ()
        bothFail =
          (notFollowedBy (token 'a') >* terminal "x")
          >|< (notFollowedBy (terminal "ab") >* terminal "y")
      parsecResult (parsecP altG "a") `shouldBe` Just 'a'
      parsecResult (parsecP altG "b") `shouldBe` Just 'b'
      let stCommit = parsecP commitG "xa"
      parsecResult stCommit `shouldBe` Nothing
      parsecLooked stCommit `shouldBe` True
      parsecUnexpected (parsecFailure stCommit) `shouldBe`
        Set.singleton (token 'a')
      let stBoth = parsecP bothFail "ab"
      parsecResult stBoth `shouldBe` Nothing
      parsecExpect (parsecFailure stBoth) `shouldBe` falseP
      parsecUnexpected (parsecFailure stBoth) `shouldBe`
        Set.fromList [token 'a', terminal "ab"]
      let
        emptyLa :: Parsector String () ()
        emptyLa = notFollowedBy mempty
      parsecFailure (parsecP emptyLa "a") `shouldBe` mempty
    it "prints and validates lookaheads in Parsector" $ do
      let
        kw
          :: ( RegGrammatical Char p
             , forall x y. (x ~ (), y ~ ()) => NotFollowed Char (p x y)
             )
          => p () ()
        kw = terminal "if" *< notFollowedBy (asIn LowercaseLetter)
        kwX, kwSpX
          :: ( RegGrammatical Char p
             , forall x y. (x ~ (), y ~ ()) => NotFollowed Char (p x y)
             )
          => p () ()
        kwX = kw >* terminal "x"
        kwSpX = kw >* terminal " x"
        commentG
          :: ( RegGrammatical Char p
             , forall x y. (x ~ (), y ~ ()) => NotFollowed Char (p x y)
             )
          => p String String
        commentG = terminal "/*"
          >* manyP (notFollowedBy (terminal "*/") >* anyToken @Char)
          *< terminal "*/"
        pairG
          :: ( RegGrammatical Char p
             , forall x y. (x ~ (), y ~ ()) => NotFollowed Char (p x y)
             )
          => p (String, String) (String, String)
        pairG = manyP (notFollowedBy (token 'b') >* anyToken @Char)
          >*< manyP (anyToken @Char)
        posAB
          :: ( RegGrammatical Char p
             , forall x y. (x ~ (), y ~ ()) => NotFollowed Char (p x y)
             )
          => p String String
        posAB = notFollowedBy (notFollowedBy (terminal "ab"))
          >* manyP (anyToken @Char)
      -- Keyword boundary
      parsecResult (unparsecP kwSpX () "") `shouldBe` Just ()
      parsecStream (unparsecP kwSpX () "") `shouldBe` "if x"
      let stKwX = unparsecP kwX () "pre: "
      parsecResult stKwX `shouldBe` Nothing
      parsecOffset stKwX `shouldBe` 2
      parsecUnexpected (parsecFailure stKwX) `shouldBe`
        Set.singleton (asIn LowercaseLetter)
      -- Delimited block comment (static SaratiReg + bidirectional Parsector)
      toList (runGrammor commentG :: SaratiReg)
        `shouldBe` "/\\*((?!\\*/)[^])*\\*/"
      parsecStream (unparsecP commentG "hello" "") `shouldBe` "/*hello*/"
      parsecResult (parsecP commentG "/*hello*/") `shouldBe` Just "hello"
      let stBadCmt = unparsecP commentG "a*/b" ""
      parsecResult stBadCmt `shouldBe` Nothing
      parsecOffset stBadCmt `shouldBe` 3
      parsecUnexpected (parsecFailure stBadCmt) `shouldBe`
        Set.singleton (terminal "*/")
      -- Per-offset check catches invalid splits even when output =~ SaratiReg
      parsecResult (unparsecP pairG ("a", "bc") "") `shouldBe` Just ("a", "bc")
      parsecResult (unparsecP pairG ("ab", "c") "") `shouldBe` Nothing
      -- Nested positive lookahead
      parsecResult (unparsecP posAB "ab" "") `shouldBe` Just "ab"
      parsecResult (unparsecP posAB "ac" "") `shouldBe` Nothing
      parsecResult (unparsecP posAB "" "") `shouldBe` Nothing
      -- Non-backtracking on deferred lookahead violation in Parsector
      let
        stmt
          :: ( RegGrammatical Char p
             , forall x y. (x ~ (), y ~ ()) => NotFollowed Char (p x y)
             )
          => p () ()
        stmt = kw >* optionP (only ()) (terminal " ") >* terminal "x"
      parsecResult (parsecP stmt "if x") `shouldBe` Just ()
      parsecResult (unparsecP stmt () "") `shouldBe` Nothing
    it "verifies deferred lookaheads in linear time on long comments" $ once $
      within 5000000 $
        let
          commentG
            :: ( RegGrammatical Char p
               , forall x y. (x ~ (), y ~ ()) => NotFollowed Char (p x y)
               )
            => p String String
          commentG = terminal "/*"
            >* manyP (notFollowedBy (terminal "*/") >* anyToken @Char)
            *< terminal "*/"
          body = replicate 8000 'a'
          expectedSeq = Seq.fromList ("/*" <> body <> "*/")
        in parsecStream (unparsecP commentG body Seq.empty) === expectedSeq
    describe "languageSample with notFollowedBy" $ do
      let machine = transducer . runSarati . fromString
      let sampled n pattern =
            evalState (take n <$> languageSample (machine pattern)) (mkStdGen 1)
      it "samples words through lookaheads, filtered by =~" $ once $
        within 5000000 $ conjoin
          [ sampled 3 "(?!a)a" === []
          , sampled 3 "a$" === ["a"]
          , sampled 3 "a*(?!a)" === ["", "a", "aa"]
          , sampled 3 "a*(?!b)c" === ["c", "ac", "aac"]
          , sampled 3 "b|a*(?!x)c" === ["b", "c", "ac"]
          ]
      modifyMaxSize (const 6) $
        prop "every word sampled in time matches its pattern" $
          forAll twoTokenRegEx $ \rex ->
            let et = transducer (pure rex)
            in forAllBlind (languageSample et) $ \sampledWords ->
              ioProperty (all (=~ et) <$> timelyPrefix 30 sampledWords)
    describe "eof, followedBy, munch, munch1, skipMunch, skipSpaces" $ do
      it "eof agrees with notFollowedBy anyToken across backends" $ do
        (eof :: RegEx Char Void) `shouldBe` notFollowedBy anyToken
        toList (eof :: SaratiReg) `shouldBe` "$"
        for_ ["", "a", "ab"] $ \s -> do
          readP_to_S (eof :: ReadP ()) s
            `shouldBe` readP_to_S (notFollowedBy anyToken :: ReadP ()) s
          parsecP (eof :: Parsector String () ()) s
            `shouldBe` parsecP (notFollowedBy anyToken) s
        let
          endWord
            :: ( RegGrammatical Char p
               , forall x y. (x ~ (), y ~ ()) => NotFollowed Char (p x y)
               )
            => p () ()
          endWord = terminal "ok" *< eof @Char
          badEnd
            :: ( RegGrammatical Char p
               , forall x y. (x ~ (), y ~ ()) => NotFollowed Char (p x y)
               )
            => p () ()
          badEnd = eof @Char >* terminal "x"
        parsecResult (parsecP endWord "ok") `shouldBe` Just ()
        parsecResult (parsecP endWord "ok!") `shouldBe` Nothing
        parsecStream (unparsecP endWord () "") `shouldBe` "ok"
        parsecResult (unparsecP badEnd () "") `shouldBe` Nothing
        parsecUnexpected (parsecFailure (unparsecP badEnd () ""))
          `shouldBe` Set.singleton anyToken
      modifyMaxSize (const 6) $
        prop "followedBy agrees with notFollowedBy . notFollowedBy" $
          forAll twoTokenRegExVoid $ \rex ->
            forAll (resize 4 (listOf (elements "ab"))) $ \s ->
              let
                fbP = followedBy rex :: Parsector String () ()
                nnP = notFollowedBy (notFollowedBy rex)
                  :: Parsector String () ()
                fbR = followedBy rex :: ReadP ()
                nnR = notFollowedBy (notFollowedBy rex) :: ReadP ()
                fbPrint = followedBy rex >* manyP (anyToken @Char)
                  :: Parsector String String String
                nnPrint = notFollowedBy (notFollowedBy rex)
                  >* manyP (anyToken @Char)
                  :: Parsector String String String
              in (followedBy rex :: RegEx Char Void)
                  === notFollowedBy (notFollowedBy rex)
                .&&. readP_to_S fbR s === readP_to_S nnR s
                .&&. parsecP fbP s === parsecP nnP s
                .&&. unparsecP fbPrint s "" === unparsecP nnPrint s ""
      it "munch and munch1 match maximally and validate on print" $ do
        let
          digits :: TokenClass Char
          digits = asIn DecimalNumber
          mDigits
            :: (RegGrammatical Char p, NotFollowed Char (p () ()))
            => p String String
          mDigits = munch digits
          m1Digits
            :: (RegGrammatical Char p, NotFollowed Char (p () ()))
            => p String String
          m1Digits = munch1 digits
          adjacent
            :: (RegGrammatical Char p, NotFollowed Char (p () ()))
            => p (String, String) (String, String)
          adjacent = munch digits >*< munch digits
          spaced
            :: (RegGrammatical Char p, NotFollowed Char (p () ()))
            => p (String, String) (String, String)
          spaced = munch1 digits *< terminal " " >*< munch1 digits
        toList (runGrammor mDigits :: SaratiReg)
          `shouldBe` "\\p{Nd}*(?!\\p{Nd})"
        toList (runGrammor m1Digits :: SaratiReg)
          `shouldBe` "\\p{Nd}+(?!\\p{Nd})"
        -- ReadP yields only the single maximal match
        readP_to_S (runJoker mDigits) "123a" `shouldBe` [("123", "a")]
        readP_to_S (runJoker mDigits) "a" `shouldBe` [("", "a")]
        readP_to_S (runJoker m1Digits) "123a" `shouldBe` [("123", "a")]
        readP_to_S (runJoker m1Digits) "a" `shouldBe` []
        -- Parsector parses maximally and rejects ambiguous print joins
        parsecResult (parsecP mDigits "123a") `shouldBe` Just "123"
        parsecStream (parsecP mDigits "123a") `shouldBe` "a"
        parsecResult (parsecP m1Digits "a") `shouldBe` Nothing
        parsecResult (unparsecP adjacent ("12", "34") "") `shouldBe` Nothing
        parsecResult (unparsecP adjacent ("12", "") "")
          `shouldBe` Just ("12", "")
        parsecStream (unparsecP spaced ("12", "34") "") `shouldBe` "12 34"
        parsecResult (parsecP spaced "12 34") `shouldBe` Just ("12", "34")
      it "skipMunch and skipSpaces skip maximally and match isSpace" $ do
        let
          spWord
            :: (RegGrammatical Char p, NotFollowed Char (p () ()))
            => p String String
          spWord = skipSpaces >* munch1 (asIn LowercaseLetter)
          badSp
            :: (RegGrammatical Char p, NotFollowed Char (p () ()))
            => p () ()
          badSp = skipSpaces >* terminal " x"
        let spCls = oneOf "\t\n\v\f\r" >|< asIn Space
        all (\c -> tokenClass spCls c == isSpace c) [minBound .. maxBound]
          `shouldBe` True
        readP_to_S (runJoker spWord) " \t\n\r\v\f\xA0hi!"
          `shouldBe` [("hi", "!")]
        parsecResult (parsecP spWord " \t\nhi!") `shouldBe` Just "hi"
        parsecStream (unparsecP spWord "hi" "") `shouldBe` "hi"
        parsecResult (unparsecP badSp () "") `shouldBe` Nothing
  describe "Numeric grammars" $ do
    let
      printFull :: Printor String Maybe a a -> a -> Maybe String
      printFull g x = ($ "") <$> printP g x
      parsecFull :: Parsector String a a -> String -> Maybe a
      parsecFull g s = case parsecP g s of
        st | null (parsecStream st) -> parsecResult st
        _ -> Nothing
    prop "binGrammar round-trips and matches Numeric.showBin" $
      \(NonNegative (n :: Integer)) ->
        let printed = printFull binGrammar n
        in printed === Just (Numeric.showBin n "")
          .&&. (printed >>= parsecFull binGrammar) === Just n
          .&&. (printed >>= \s -> parsecFull binGrammar ("00" <> s)) === Just n
          .&&. parsecStream (unparsecP binGrammar n "") === Numeric.showBin n ""
    prop "octGrammar round-trips and matches Numeric.showOct" $
      \(NonNegative (n :: Integer)) ->
        let printed = printFull octGrammar n
        in printed === Just (Numeric.showOct n "")
          .&&. (printed >>= parsecFull octGrammar) === Just n
          .&&. parsecStream (unparsecP octGrammar n "") === Numeric.showOct n ""
    prop "decGrammar round-trips and matches Numeric.showInt" $
      \(NonNegative (n :: Integer)) ->
        let printed = printFull decGrammar n
        in printed === Just (Numeric.showInt n "")
          .&&. (printed >>= parsecFull decGrammar) === Just n
          .&&. parsecStream (unparsecP decGrammar n "") === Numeric.showInt n ""
    prop "hexGrammar round-trips (upper & lower) and matches Numeric.showHex" $
      \(NonNegative (n :: Integer)) ->
        let
          printed = printFull hexGrammar n
          expected = Numeric.showHex n ""
        in printed === Just expected
          .&&. (printed >>= parsecFull hexGrammar) === Just n
          .&&. parsecFull hexGrammar (map toUpper expected) === Just n
          .&&. parsecStream (unparsecP hexGrammar n "") === expected
    prop "signedGrammar decGrammar round-trips signed Integers" $
      \(n :: Integer) ->
        let
          g :: RegGrammatical Char p => p Integer Integer
          g = signedGrammar decGrammar
          printed = printFull g n
        in printed === Just (show n)
          .&&. (printed >>= parsecFull g) === Just n
          .&&. parsecStream (unparsecP g n "") === show n
    it "signedGrammar round-trips every Int8, & the least Int" $ do
      let
        signed :: (Integral a, RegGrammatical Char p) => p a a
        signed = signedGrammar decGrammar
      for_ [minBound .. maxBound :: Int8] $ \n -> do
        printFull signed n `shouldBe` Just (show n)
        parsecFull signed (show n) `shouldBe` Just n
        parsecStream (unparsecP signed n "") `shouldBe` show n
      printFull signed (minBound :: Int) `shouldBe` Just (show (minBound :: Int))
      printFull (signedGrammar hexGrammar) (minBound :: Int8) `shouldBe` Just "-80"
    prop "floatGrammar round-trips non-negative finite Doubles" $
      \(NonNegative (x :: Double)) -> not (isNaN x || isInfinite x) ==>
        let
          printed = printFull floatGrammar x
          expected = Numeric.showFloat (abs x) ""
        in printed === Just expected
          .&&. (printed >>= parsecFull floatGrammar) === Just x
          .&&. parsecStream (unparsecP floatGrammar x "") === expected
    prop "signedGrammar floatGrammar round-trips finite Doubles" $
      \(x :: Double) -> not (isNaN x || isInfinite x) ==>
        let
          g :: RegGrammatical Char p => p Double Double
          g = signedGrammar floatGrammar
          printed = printFull g x
        in (printed >>= parsecFull g) === Just x
    it "handles Numeric edge cases cleanly" $ do
      let
        badBase :: RegGrammatical Char p => p Integer Integer
        badBase = intAtBaseGrammar 1 (only 0 >? terminal "0")
      printFull (decGrammar @Integer) (-1) `shouldBe` Nothing
      printFull (binGrammar @Integer) (-1) `shouldBe` Nothing
      printFull (octGrammar @Integer) (-1) `shouldBe` Nothing
      printFull (hexGrammar @Integer) (-1) `shouldBe` Nothing
      printFull badBase 0 `shouldBe` Nothing
      parsecFull badBase "0" `shouldBe` Nothing
      printFull digitsGrammar "" `shouldBe` Nothing
      printFull digitsGrammar "12a" `shouldBe` Nothing
      parsecFull digitsGrammar "007" `shouldBe` Just "007"
      parsecFull (signedGrammar (decGrammar @Integer)) "+42" `shouldBe` Nothing
      printFull (floatGrammar @Double) (-1.0) `shouldBe` Nothing
      printFull (floatGrammar @Double) (0 / 0) `shouldBe` Nothing
      printFull (floatGrammar @Double) (1 / 0) `shouldBe` Nothing
      printFull (floatGrammar @Double) (-0.0) `shouldBe` Just "0.0"
      parsecFull (floatGrammar @Double) "1.5E+2" `shouldBe` Just 150.0
      parsecFull (floatGrammar @Double) "1e999999999999999999" `shouldBe` Just (1 / 0)
      parsecFull (floatGrammar @Double) "1e-999999999999999999" `shouldBe` Just 0.0
      parsecFull (floatGrammar @Double) "0e999999999999999999" `shouldBe` Just 0.0
      parsecFull (floatGrammar @Double) ".5" `shouldBe` Nothing
      parsecFull (floatGrammar @Double) "1." `shouldBe` Nothing
  describe "ll1Conflicts" $ do
    let
      conflicts :: String -> [LL1Conflict Char]
      conflicts = ll1Conflicts . runSarati . fromString
      sorts :: String -> [LL1ConflictSort]
      sorts = map conflictSort . conflicts
    it "reports each LL(1) conflict sort" $ do
      -- Clean LL(1) grammars
      conflicts "a|b" `shouldBe` []
      conflicts "a*b" `shouldBe` []
      conflicts "a{2}a" `shouldBe` []
      conflicts "a{0}a" `shouldBe` []
      conflicts "a{3,2}a" `shouldBe` []
      -- FIRST/FIRST overlap (with exact TokenClass intersection)
      map (\c -> (conflictSort c, conflictTokens c)) (conflicts "ab|ac")
        `shouldBe` [(LL1FirstFirst, token 'a')]
      -- FIRST/FOLLOW overlap on repetitions and options
      sorts "[ab]*a" `shouldBe` [LL1FirstFollow]
      sorts "[ab]+a" `shouldBe` [LL1FirstFollow]
      sorts "a?a" `shouldBe` [LL1FirstFollow]
      sorts "a{1,3}a" `shouldBe` [LL1FirstFollow]
      sorts "\\q{r}a\n{r} = a*" `shouldBe` [LL1FirstFollow]
      -- Nullable repetition / option
      sorts "\\q{e}*\n{e} = " `shouldBe` [LL1NullableRepetition]
      sorts "(a?)*" `shouldBe` [LL1NullableRepetition, LL1FirstFollow]
      sorts "(a*)+" `shouldBe` [LL1NullableRepetition, LL1FirstFollow]
      sorts "(a?){1,3}" `shouldBe` [LL1NullableRepetition, LL1FirstFollow]
      -- Nullable alternatives & nullable before consuming
      sorts "\\q{x}|\\q{y}\n{x} = \n{y} = "
        `shouldBe` [LL1NullableAlternatives]
      sorts "\\q{x}|\\q{y}\n{x} = a?\n{y} = b?"
        `shouldBe` [LL1NullableAlternatives, LL1NullableFirst]
      sorts "\\q{x}|b\n{x} = a?" `shouldBe` [LL1NullableFirst]
      sorts "(\\q{x}|\\q{y})a\n{x} = a|$\n{y} = (?=[^])"
        `shouldBe` [LL1FirstFollow]
      -- Left recursion (direct, indirect, and via nullable prefix)
      sorts "\\q{s}\n{s} = \\q{s}a|b" `shouldSatisfy` elem LL1LeftRecursion
      sorts "\\q{s}\n{s} = a?\\q{s}a|b" `shouldSatisfy` elem LL1LeftRecursion
      sorts "\\q{s}\n{s} = $\\q{s}|b" `shouldSatisfy` elem LL1LeftRecursion
    it "narrows 1-token lookahead for eof, munch, and single-token guards" $ do
      -- Single-token lookahead disambiguates alternatives and repetitions
      conflicts "(?!a)[^]|a" `shouldBe` []
      conflicts "(?=a)[^]|(?!a)[^]" `shouldBe` []
      conflicts "(?!a)(?=b)[^]|a" `shouldBe` []
      conflicts "(?=ab)[^]|b" `shouldBe` []
      conflicts "a*(?!a)a" `shouldBe` []
      conflicts "a*$" `shouldBe` []
      conflicts "$|a" `shouldBe` []
      conflicts "(?!a)|a" `shouldBe` []
      conflicts "$|(?=a)" `shouldBe` []
      -- Still flags genuine conflicts when lookahead does not disambiguate
      sorts "(?!b)|a" `shouldBe` [LL1NullableFirst]
      sorts "(?!ab)|a" `shouldBe` [LL1NullableFirst]
      sorts "(?=ab)[^]|a" `shouldBe` [LL1FirstFirst]
      sorts "a*(?!ab)a" `shouldBe` [LL1FirstFollow]
      -- Works directly with munch / munch1 / skipSpaces
      let
        pairMunch
          :: (RegGrammatical Char p, NotFollowed Char (p () ()))
          => p (String, String) (String, String)
        pairMunch = munch (asIn DecimalNumber) >*< munch (asIn DecimalNumber)
      ll1Conflicts (runGrammor pairMunch) `shouldBe` []
  describe "parseForest and printForest" $ do
    let
      machine = transducer . runSarati . fromString
      forest pat = parseForest (machine pat)
    it "emits one derivation tree per parse for nullable nonterminals" $ do
      forest "\\q{a}\n{a} = \\q{b}x\n{b} = y?" "x" `shouldBe`
        ([[ParseRule "a" [ParseRule "b" [], ParseToken 'x']]], "")
      forest "\\q{a}\n{a} = \\q{b}\n{b} = " "" `shouldBe`
        ([[ParseRule "a" [ParseRule "b" []]]], "")
      forest "\\q{c}\n{c} = (?!x)\\q{b}\n{b} = " "" `shouldBe`
        ([[ParseRule "c" [ParseRule "b" []]]], "")
      forest "\\q{a}\n{a} = \\q{b}\n{b} = \\q{a}|" "" `shouldBe`
        ([[ParseRule "a" [ParseRule "b" []]]], "")
    it "keeps parses separate and distinguishes empty from failure" $ do
      let amb = machine "\\q{s}\n{s} = \\q{s}\\q{s}|a"
      let (parses, rest) = parseForest amb "aaa"
      rest `shouldBe` ""
      length parses `shouldBe` 2
      for_ parses $ \p -> printForest amb p "" `shouldBe` Just "aaa"
      parseForest (machine "a?") "b" `shouldBe` ([[]], "b")
      parseForest (machine "a") "b" `shouldBe` ([], "b")
    it "validates trees, rule boundaries, and lookaheads in printForest" $ do
      let
        nullableLead = machine "\\q{a}\n{a} = \\q{b}x\n{b} = y?"
        idCfg = machine "\\q{id}\n{id} = a+(?!a)"
        guarded = machine "(?!a)[^]"
      printForest nullableLead
        [ParseRule "a" [ParseRule "b" [], ParseToken 'x']] ""
        `shouldBe` Just "x"
      -- Missing mandatory nullable rule node is rejected
      printForest nullableLead [ParseRule "a" [ParseToken 'x']] ""
        `shouldBe` Nothing
      -- Wrong token or unknown rule is rejected
      printForest nullableLead
        [ParseRule "a" [ParseRule "b" [], ParseToken 'z']] ""
        `shouldBe` Nothing
      printForest nullableLead [ParseRule "nope" []] ""
        `shouldBe` Nothing
      -- Lookaheads are enforced against the trailing suffix
      let idTree = [ParseRule "id" [ParseToken 'a', ParseToken 'a']]
      printForest idCfg idTree "" `shouldBe` Just "aa"
      printForest idCfg idTree "b" `shouldBe` Just "aab"
      printForest idCfg idTree "a" `shouldBe` Nothing
      printForest guarded [ParseToken 'b'] "" `shouldBe` Just "b"
      printForest guarded [ParseToken 'a'] "" `shouldBe` Nothing

-- | A `SaratiReg` as its printed text parses, which `read` reads.
reparsed :: SaratiReg -> SaratiReg
reparsed = fromList . toList

{- | Up to @n@ words of a sample, as many as are each sampled within 0.1s,
since lookaheads may leave fewer words than `languageSample` searches.
-}
timelyPrefix :: Int -> [String] -> IO [String]
timelyPrefix n sampledWords
  | n <= 0 = pure []
  | otherwise = timeout 100000 (evaluate (spine sampledWords)) >>= \case
      Just (Just (word, rest)) -> (word :) <$> timelyPrefix (n - 1) rest
      _ -> pure []
  where
    spine = \case
      [] -> Nothing
      word : rest -> length word `seq` Just (word, rest)


