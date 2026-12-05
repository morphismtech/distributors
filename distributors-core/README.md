# Distributors
## Unifying Parsers, Printers & Grammars

[![GithubWorkflowCI](https://github.com/morphismtech/distributors/actions/workflows/ci.yml/badge.svg)](https://github.com/morphismtech/distributors/actions/workflows/ci.yml)

[Github](https://github.com/morphismtech/distributors)

[Hackage](https://hackage.haskell.org/package/distributors)

[YouTube](https://www.youtube.com/watch?v=tZErj7XYpVI)

This library provides mathematically inspired abstractions for coders to write parsers that can also be inverted to printers.

## introduction
The term "distributor" is a synonym for "[profunctor](https://ncatlab.org/nlab/show/profunctor)". Jean Bénabou who invented the term and originally used “profunctor,” then preferred “[distributor](http://www.entretemps.asso.fr/maths/Distributors.pdf)”, which is supposed to carry the intuition that a distributor generalizes a functor in a similar way to how a distribution generalizes a function.

[Bénabou](http://cahierstgdc.com/wp-content/uploads/2022/07/F.-BORCEUX-LXIII-3.pdf) in his time introduced the notions of enriched categories, bicategories as well as distributors and invented the term monad. He was lost to us on 11, February 2022 and this library is dedicated to his memory.

Since "profunctor" became the standard nomenclature, we reappropriate "distributor" to describe a profunctor on a [distributive category](https://ncatlab.org/nlab/show/distributive+category).

This library provides a study of distributor theory and optics,
and their application to invertible grammar theory.

## previous work

The results concerning invertible parsers are a profunctorial interpretation of [Invertible Syntax Descriptions](https://www.mathematik.uni-marburg.de/~rendel/rendel10invertible.pdf) by Tillman Rendel & Klaus Ostermann.

While `Distributor`s in the library are lax distributive endoprofunctors, a mathematical treatment of strong (i.e. with invertible structure morphisms) distributors is given by Travis Squires in [Profunctors and Distributive Categories](https://central.bac-lac.gc.ca/.item?id=MR31635).

The idea for unifying Backus-Naur grammars with parsers comes from Joachim Breitner in a post [Showcasing Applicative](https://www.joachim-breitner.de/blog/710-Showcasing_Applicative).

The idea for using monadic profunctors for reversible context-sensitive grammars
comes from Li-Yao Xia, in some posts and a paper but particularly
this post on [Monadic profunctors for bidirectional programming](https://blog.poisson.chat/posts/2017-01-01-monadic-profunctors.html).

The person deserving the most credit for bringing the power of optics to programming, with his [lens library](https://github.com/ekmett/lens/), is Ed Kmett, to whom I am very grateful for teaching me a lot.

None of the ideas in this library are particularly original and a lot of related ideas have been explored, in Tom Ellis' [product-profunctors](https://github.com/tomjaguarpaw/product-profunctors) as well as Sjoerd Visscher's [one-liner](https://github.com/sjoerdvisscher/one-liner) and more. Such explorations are _not_ limited to Haskell. Brandon Williams and Stephen Celis' excellent [swift-parsing](https://github.com/pointfreeco/swift-parsing) was also influenced by invertible parser theory.

Some optics in this library are [grates, a new kind of optic](https://r6research.livejournal.com/28050.html), discovered by Russel O'Connor and James Deikun; monocles which are studied by Alexandre Garcia de Oliveira, Mauro Jaskelioff, and Ana Cristina Vieira de Melo in [On Structuring Functional Programs with Monoidal Profunctors](https://arxiv.org/abs/2207.00852); and withers, discovered by Chris Penner in [Composable filters using Witherable optics](https://chrispenner.ca/posts/witherable-optics).

## contributing

Contributors are welcome. The [Issues](https://github.com/morphismtech/distributors/issues) page is a good place to communicate.

## diagram

A graph of optics inclusions.

```
[Fold]                        [Setter]    [Wither]      [Review]    [Varifocal]
 ^ ^                           ^    ^       ^                ^           ^
 | |                           |    |       |                |           |
 | |                   +-------+    |       |                |           |
 | |                   |   +--------|-------+                |           |
 +-|---------------+   |   |        |                        |           |
   |               |   |   |        |                        |           |
[Fold1]           [Traversal]       |                        |        [Bifocal]
  ^ ^               ^ ^ ^           |                        |          ^  ^
  | |               | | |           |                        |          |  |
  | |               | | |           |                    +---|----------|--+
  | |               | | |           |                    |   |          |
  | +------+    +---+ | |           |                    |   |          |
  |        |    |     | |           |                    |   |          |
[Getter] [Traversal1] | |           |             [Prismoid] |          |
   ^        ^         | |           |               ^  ^     |          |
   |        |         | |           |               |  |     |          |
   |        |         | +-----------|-------------+ |  |     |          |
   |        |         |             |             | |  |     |          |
   |  +-----+         |   +---------|-------------|-|--+     |          |
   |  |               |   |         |             | |        |          |
  [Lens]            [Diopter]   [Grate]           | |        |    [PartialIso]
    ^                  ^  ^        ^              | |        |        ^
    |                  |  |        |              | |        |        |
    |                  |  |        |              | |        |        |
    |                  |  +-+      |              | |+-------+        |
    +-+    +-----------+    |     ++              | ||+---------------+
      |    |                |     |               | |||
    [Comonocle]            [Monocle]             [Prism]
         ^                      ^                  ^
         |                      |                  |
         |                      |                  |
         +---------------------+|                  |
                               ||+-----------------+
                              [Iso]
                                ^
                                |
                                |
                                |
                                |
                            [Equality]
```
