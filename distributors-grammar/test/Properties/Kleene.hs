{-# LANGUAGE CPP #-}
{-# OPTIONS_GHC -Wno-orphans #-}
module Properties.Kleene (kleeneProperties) where

import Control.Lens.Grammar
import Control.Monad (replicateM)
import Data.Char (isControl)
import Data.Foldable (for_)
import Data.List (inits, tails)
import Data.String (fromString)
import Data.Void (Void)
import GHC.Exts (fromList, toList)
import Test.Hspec
import Test.Hspec.QuickCheck (modifyMaxSize, modifyMaxSuccess, prop)
import Test.QuickCheck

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
        ]

-- | Regular expressions over two tokens, so that items repeat,
-- & sequences often begin with nullable items.
twoTokenRegEx :: Gen (RegEx Char String)
twoTokenRegEx = sized go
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
      ]

-- | Patterns whose derivatives solve equations of their rules.
derivativePatterns :: [String]
derivativePatterns =
  [ "{start} = a?b"
  , "{start} = (a?b?)*a"
  , "{start} = (a|b?)(a|b?)(a|b?)?a"
  -- right, middle, left & hidden left recursion
  , "{start} = \\q{s}\n{s} = a\\q{s}|b"
  , "{start} = \\q{s}\n{s} = a\\q{s}b|"
  , "{start} = \\q{s}\n{s} = \\q{s}a|b"
  , "{start} = \\q{s}\n{s} = a?\\q{s}a|b"
  -- itself, ambiguous & mutual left recursion
  , "{start} = \\q{s}\n{s} = \\q{s}|b"
  , "{start} = \\q{s}\n{s} = \\q{s}\\q{s}|a|"
  , "{start} = \\q{s}\n{s} = \\q{t}a|b\n{t} = \\q{s}b|a"
  ]

kleeneProperties :: Spec
kleeneProperties = do
  -- Small regular expressions, since `readG` backtracks exponentially.
  describe "Read & Show, as of strings" $ modifyMaxSize (const 8) $ do
    prop "read . show = id for SaratiReg" $ \(x :: RegEx Char Void) ->
      let r = reparsed (SaratiReg x) in read (show r) === r
    prop "reads a SaratiReg within a list & a Maybe" $ \(x :: RegEx Char Void) ->
      let r = reparsed (SaratiReg x)
      in read (show [r, r]) === [r, r] .&&. read (show (Just r)) === Just r
    prop "reads a SaratiReg, leaving the rest" $ \(x :: RegEx Char Void) ->
      let r = reparsed (SaratiReg x)
      in reads (show r <> " rest") === [(r, " rest")]
    it "read . show = id for RegBnf" $ do
      let bnf = fromString "{start} = \\q{a}|b*\n{a} = a" :: RegBnf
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
    prop "(x >|< y) >|< z = x >|< (y >|< z)" $ \(x :: RegEx Char Void) y z ->
      ((x >|< y) >|< z) === (x >|< (y >|< z))
    prop "TokenClass: (x >|< y) >|< z = x >|< (y >|< z)" $
      \(x :: TokenClass Char) y z ->
        ((x >|< y) >|< z) === (x >|< (y >|< z))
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
        (word =~ rex) `shouldBe` (word =~ liftBnf0 rex)
  describe "diffB, the Brzozowski derivative" $ do
    it "a?b by b matches the empty word, not a" $ do
      let aOptB = liftBnf0 (optK (token 'a') <> token 'b' :: RegEx Char String)
      ("" =~ diffB "b" aOptB) `shouldBe` True
      ("a" =~ diffB "b" aOptB) `shouldBe` False
    modifyMaxSize (const 6) $ modifyMaxSuccess (const 500) $
      prop "w =~ diffB [c] x = (c : w) =~ x, over two tokens" $
        forAll twoTokenRegEx $ \x -> forAll (elements "ab") $ \c ->
          conjoin
            [ counterexample (c : w)
                ((w =~ diffB [c] (liftBnf0 x)) === ((c : w) =~ x))
            | n <- [0 .. 4], w <- replicateM n "ab" ]
    -- Within a time limit, as left recursion hung.
    describe "matches suffixes as the pattern matches words" $
      for_ derivativePatterns $ \pattern -> it (show pattern) $
        once $ within 5000000 $
          let bnf = runRegBnf (fromString pattern)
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

-- | A `SaratiReg` as its printed text parses, which `read` reads.
reparsed :: SaratiReg -> SaratiReg
reparsed = fromList . toList


