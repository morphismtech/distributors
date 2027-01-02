# Sarati 1.0 Language Specification

**Status:** Draft Standard  
**Version:** 1.0  
**Scope:** Formal grammar notation for languages over streams of Unicode code
points

---

## 1. Introduction

**Sarati** is a formal language for describing languages over streams of
Unicode code points. The name derives from the *sarati* of Rúmil, the earliest
Elvish writing system in J. R. R. Tolkien's legendarium [Tolkien 1994]. It is
designed around two goals:

1. **Strict algebraic layering.** Following the lower tiers of the Chomsky
   hierarchy [Chomsky 1959], Sarati consists of three nested sublanguages:

   ```
   Character Classes (SaratiChar) ⊂ Regular Grammars (SaratiReg) ⊂ Context-Free Grammars (Sarati)
   ```

   Every valid Character Class is a valid Regular Grammar with the same
   denotation, and every valid Regular Grammar is a valid Context-Free Grammar
   with the same denotation.

   *(Terminology note: In formal language theory, "regular grammar" often
   refers to right-linear productions. Sarati uses "Regular Grammar" to mean
   a grammar denoting a regular language expressed in regular-expression
   syntax.)*

2. **Unambiguous syntax with multiple semantics.** Every valid Sarati document
   has a unique abstract syntax tree (§6), and interpretations are defined by
   folding over that syntax (§7.1). Whole-string pattern matching is one
   interpretation among others—such as parsers, printers, derivatives,
   transducers, generators, and static analyses.

### 1.1 Conformance Terminology

The key words **MUST**, **MUST NOT**, **REQUIRED**, **SHOULD**, **SHOULD NOT**,
and **MAY** in this document are to be interpreted as described in [RFC 2119]
and [RFC 8174] when, and only when, they appear in all capitals.

### 1.2 Alphabet, Encoding, and Unicode Version

- The **alphabet** `Σ` is the set of Unicode code points from `U+0000` to
  `U+10FFFF` inclusive ([Unicode] §3.4, definition D10). Surrogate code
  points (`U+D800..U+DFFF`) are members of `Σ` so that General Category `Cs`
  (§2.4) is non-empty.
- A **string** (or *word*) is a finite sequence `w ∈ Σ*`. The empty string is
  denoted `ε`.
- **Whole-string matching:** Matching a word `w` against a Sarati grammar tests
  whether the *entire* word belongs to the grammar's language. Sarati has no
  implicit substring search and no start anchor (`^`); the end-of-input
  assertion `$` is a zero-width lookahead equivalent to `(?![^])` (§4.1.1).
- **Document encoding and normalization:** When stored or transmitted as bytes,
  a Sarati document **SHOULD** be encoded in UTF-8 [RFC 3629] without a
  byte-order mark.
  (Because UTF-8 cannot encode raw surrogates, surrogate code points in Sarati
  syntax are always written using `\x{H}` escapes; §2.2.) Implementations
  **MUST NOT** apply Unicode normalization (NFC, NFD, NFKC, or NFKD) to Sarati
  text before parsing, as normalization alters code-point sequences (for
  example, turning the two-character class `[e◌́]` into the one-character class
  `[é]`).
- **Line breaks:** Line breaks in Sarati documents are delimited strictly
  by Line Feed (`U+000A`). Carriage Return (`U+000D`) is not a line terminator
  and **MUST NOT** appear unescaped in a Sarati document.
- **Unicode version:** Character category membership (§2.4) depends on the
  version of Unicode. A conforming implementation **MUST** state the Unicode
  version whose `General_Category` values it uses, and **SHOULD** use a recent
  version.

---

## 2. Lexical Structure

All three sublanguages share a single, context-independent lexical grammar for
character literals and escapes. A character token (`char`) has the same syntax
everywhere it appears: standalone, inside `[...]`, inside `[^...]`, and inside
rule names `{name}`.

### 2.1 Reserved Characters

Thirteen ASCII characters are **reserved** (metacharacters):

```
$  (  )  *  +  ?  [  \  ]  ^  {  |  }
```

A reserved character **MUST** be preceded by `\` when denoting itself as a
literal character.

### 2.2 Unescaped Character Literals

An unescaped literal character is any code point `c ∈ Σ` such that:

1. `c` is not one of the thirteen reserved characters (§2.1), and
2. `c` does not belong to any of the five Unicode General Categories `Zl`
   (Line_Separator), `Zp` (Paragraph_Separator), `Cc` (Control), `Cf` (Format),
   or `Cs` (Surrogate).

Excluding `Zl`, `Zp`, `Cc`, `Cf`, and `Cs` from unescaped literals ensures
that:

- No unescaped line break (`U+000A`, `U+000D`, `U+2028`, `U+2029`) can appear
  inside an expression, keeping Sarati line splitting unambiguous;
- Surrogate code points (`Cs`) cannot appear raw, keeping Sarati documents
  valid UTF-8; and
- Invisible bidirectional overrides and format controls (`Cf`, such as
  `U+202E` and `U+FEFF`) cannot hide in source text.

Ordinary spaces (`U+0020`), `.` (`U+002E`), and `-` (`U+002D`) are **not**
reserved: Sarati has no character-range syntax (`a-z`) and `.` is a literal
full stop, not a wildcard.

### 2.3 Character Escapes

A backslash `\` introduces an escape sequence. Within `char`, the valid forms
are:

| Form | Meaning |
| --- | --- |
| `\$` `\(` `\)` `\*` `\+` `\?` `\[` `\\` `\]` `\^` `\{` `\|` `\}` | The literal reserved character |
| `\a` | Bell (`U+0007`) |
| `\t` | Horizontal Tab (`U+0009`) |
| `\n` | Line Feed (`U+000A`) |
| `\v` | Vertical Tab (`U+000B`) |
| `\f` | Form Feed (`U+000C`) |
| `\r` | Carriage Return (`U+000D`) |
| `\x{H}` | Unicode code point with hexadecimal value `H` |

For `\x{H}`:

- `H` **MUST** be a non-empty sequence of ASCII hexadecimal digits
  (`0`–`9`, `a`–`f`, `A`–`F`).
- The numeric value of `H` **MUST** satisfy `0x0000 ≤ H ≤ 0x10FFFF`. Larger
  values are ill-formed.
- Any code point in `Σ`—not only escaped categories—**MAY** be written using
  `\x{H}` (for example, `\x{61}` and `a` denote the same character). Leading
  zeros in `H` are permitted on parse.

The escape introducers `\p`, `\P`, and `\q` are reserved for Unicode category
tests (§3.1.3) and nonterminal references (§5.1). Any other `\c` sequence is
ill-formed and reserved for future versions of Sarati.

### 2.4 Unicode General Categories

Sarati recognizes the 30 two-letter `General_Category` short names defined by
[UAX #44] Table 12:

| Short | Long name | Short | Long name |
| --- | --- | --- | --- |
| `Lu` | Uppercase_Letter | `Pi` | Initial_Punctuation |
| `Ll` | Lowercase_Letter | `Pf` | Final_Punctuation |
| `Lt` | Titlecase_Letter | `Po` | Other_Punctuation |
| `Lm` | Modifier_Letter | `Sm` | Math_Symbol |
| `Lo` | Other_Letter | `Sc` | Currency_Symbol |
| `Mn` | Nonspacing_Mark | `Sk` | Modifier_Symbol |
| `Mc` | Spacing_Mark | `So` | Other_Symbol |
| `Me` | Enclosing_Mark | `Zs` | Space_Separator |
| `Nd` | Decimal_Number | `Zl` | Line_Separator |
| `Nl` | Letter_Number | `Zp` | Paragraph_Separator |
| `No` | Other_Number | `Cc` | Control |
| `Pc` | Connector_Punctuation | `Cf` | Format |
| `Pd` | Dash_Punctuation | `Cs` | Surrogate |
| `Ps` | Open_Punctuation | `Co` | Private_Use |
| `Pe` | Close_Punctuation | `Cn` | Unassigned |

Reading column by column (`Lu`, `Ll`, `Lt`, ..., `Co`, `Cn`) defines the
**canonical category order** used in §8.2.

Let `𝒰` denote this 30-element set and `cat : Σ → 𝒰` denote the Unicode General
Category function of the implementation's stated Unicode version.

---

## 3. Sublanguage 1: Character Classes (SaratiChar)

A **Character Class** describes a set of single Unicode code points
(`L ⊆ Σ`, equivalently `L ⊆ Σ¹`). Every string matched by a Character Class has
length 1.

### 3.1 Syntax

#### 3.1.1 Single Characters

A single `char` (§2) denotes the singleton set `{c}`:

```
a        \n        \+        \x{3bb}
```

#### 3.1.2 Positive Character Lists

A bracketed list `[c₁...cₖ]` (`k ≥ 0`) denotes `{c₁, ..., cₖ}`:

- `[]` (`k = 0`) denotes the **empty class** `∅` (failure / bottom `⊥`).
- `[x]` denotes `{x}`, equivalent to `x`.
- `[xyz]` denotes `{x, y, z}`. Order and duplicates are semantically
  irrelevant.
- `[a-z]` denotes the three-character set `{'a', '-', 'z'}` (there is no range
  operator).
- Brackets **MUST NOT** be nested; `[` and `]` inside `[...]` **MUST** be
  escaped as `\[` and `\]`.
- Because `^` is reserved, a literal `^` inside `[...]` is always written `\^`,
  never bare `^`.

#### 3.1.3 Unicode Category Tests

- **Positive category test:** `\p{cat}` where `cat ∈ 𝒰`. Denotes
  `{c ∈ Σ | cat(c) = cat}`.
- **Negative category test:** `\P{cat₁|...|catₘ}` (`m ≥ 1`, each `catᵢ ∈ 𝒰`).
  Denotes `{c ∈ Σ | cat(c) ∉ {cat₁, ..., catₘ}}`.

Multiple categories are permitted inside `\P{...}` so that intersections of
negated categories are directly expressible (see §7.2.1). Unions of positive
categories are expressed with disjunction: `\p{Lu}|\p{Ll}`.

#### 3.1.4 Negated Character Lists and Conjunction

A negated bracketed class has the form:

```
[^c₁...cₖ]
[^c₁...cₖ\p{cat}]
[^c₁...cₖ\P{cat₁|...|catₘ}]
```

where `k ≥ 0` and all listed characters `c₁...cₖ` **MUST** precede the optional
category test:

- `[^]` (`k = 0`, no category test) is the **wildcard**, denoting `Σ` (any
  single character / top `⊤`).
- `[^xyz]` denotes `Σ \ {x, y, z}`.
- `[^xyz\p{cat}]` denotes `(Σ \ {x, y, z}) ∩ ⟦\p{cat}⟧`.
- `[^xyz\P{cat₁|...|catₘ}]` denotes
  `(Σ \ {x, y, z}) ∩ ⟦\P{cat₁|...|catₘ}⟧`.

> **Normative Note on Polarity:** In `[^xyz\p{cat}]` and `[^xyz\P{...}]`, the
> leading `^` negates *only* the listed characters `xyz`. The trailing category
> test carries its own polarity (`\p` positive, `\P` negative) and is conjoined
> (`∩`) with the negated character list. In particular, when `k = 0`,
> `[^\p{cat}]` is equivalent to `\p{cat}` (not `\P{cat}`), and
> `[^\P{cat₁|...|catₘ}]` is equivalent to `\P{cat₁|...|catₘ}`.

#### 3.1.5 Disjunction

If `α` and `β` are Character Classes, then `α|β` is a Character Class denoting
`⟦α⟧ ∪ ⟦β⟧`.

Parentheses `(...)` are not part of SaratiChar because `|` is the only binary
operator at Level 1 and is associative. The empty string `""` is **not** a
valid SaratiChar expression (it belongs to Level 2, denoting `{ε}`).

### 3.2 Formal Grammar of SaratiChar

The complete syntax of SaratiChar, expressed in Sarati itself:

```sarati
\q{cc}
{cat} = Lu|Ll|Lt|Lm|Lo|Mn|Mc|Me|Nd|Nl|No|Pc|Pd|Ps|Pe|Pi|Pf|Po|Sm|Sc|Sk|So|Zs|Zl|Zp|Cc|Cf|Cs|Co|Cn
{cc} = \q{class-atom}(\|\q{class-atom})*
{char} = [^\$\(\)\*\+\?\[\\\]\^\{\|\}\P{Zl|Zp|Cc|Cf|Cs}]|\\\q{char-escape}
{char-escape} = [\$\(\)\*\+\?\[\\\]\^\{\|\}]|\q{char-special}
{char-special} = [afnrtv]|x\{\q{hex-code}\}
{class-atom} = \q{char}|\[\q{char}*\]|\q{class-cat}|\[\^\q{char}*\q{class-cat}?\]
{class-cat} = \\p\{\q{cat}\}|\\P\{\q{cat}(\|\q{cat})*\}
{hex} = [0123456789ABCDEFabcdef]
{hex-code} = 0+\q{hex-nz}?|\q{hex-nz}
{hex-nz} = 1(0\q{hex}{0,4}|[123456789ABCDEFabcdef]\q{hex}{0,3})?|[23456789ABCDEFabcdef]\q{hex}{0,4}
```

---

## 4. Sublanguage 2: Regular Grammars (SaratiReg)

A **Regular Grammar** describes a regular language `L ⊆ Σ*` of finite strings
over `Σ` in the regular-expression notation originating with [Kleene 1956].

### 4.1 Syntax

SaratiReg extends SaratiChar with grouping, postfix quantifiers, concatenation
(including the empty string), and alternation over sequences.

#### 4.1.1 Atoms

An atom in SaratiReg is one of:

1. Any `class-atom` from Level 1 (§3.1.1–§3.1.4),
2. The **end-of-input assertion** `$`,
3. A **negative lookahead** `(?!α)`, where `α` is a Regular Grammar
   (SaratiReg),
4. A **positive lookahead** `(?=α)`, where `α` is a Regular Grammar
   (SaratiReg), or
5. A parenthesized Regular Grammar `(α)`.

Note that `()` is valid and denotes `{ε}`. Lookaheads and `$` are zero-width
assertions (§7.1.1):

- `(?!α)` matches `ε` without consuming input if and only if no prefix of the
  remaining input matches `α`.
- `(?=α)` matches `ε` without consuming input if and only if some prefix of the
  remaining input matches `α`; it is equivalent to `(?!(?!α))`.
- `$` matches `ε` without consuming input if and only if no characters remain;
  it is equivalent to `(?![^])`.

Because `α` is a SaratiReg expression, lookaheads may be nested, and in
Level 3 (§5) `α` **MUST NOT** contain nonterminal references `\q{...}`.
Sarati supports forward lookahead (`(?!α)`, `(?=α)`, `$`) only; it has no
lookbehind assertions (`(?<=α)`, `(?<!α)`) and no start-of-input anchor (`^`).

#### 4.1.2 Quantifiers

An atom `α` **MAY** be followed by at most one postfix quantifier:

| Form | Name | Language Semantics |
| --- | --- | --- |
| `α?` | Optional | `⟦α⟧ ∪ {ε}` |
| `α*` | Kleene star | `⋃_{k ≥ 0} ⟦α⟧^k` |
| `α+` | Kleene plus | `⋃_{k ≥ 1} ⟦α⟧^k` |
| `α{n}` | Exact count | `⟦α⟧^n` |
| `α{n,}` | At least `n` | `⋃_{k ≥ n} ⟦α⟧^k` |
| `α{n,m}` | Bounded range | `⋃_{k = n}^{m} ⟦α⟧^k` |

where `n` and `m` are non-negative decimal integers composed of ASCII digits
(`0`–`9`):

- **Leading zeros:** Leading zeros in `n` and `m` (e.g. `a{03}`) are permitted
  on parse and denote the same integer without leading zeros.
- **Empty range (`n > m`):** When `n > m` (such as `a{3,2}`), the union
  `⋃_{k = n}^{m} ⟦α⟧^k` is empty, so `α{n,m}` is valid and denotes failure `∅`
  (equivalent to `[]`). Implementations **MAY** emit a diagnostic warning.
- **Count limits:** An implementation **MAY** reject quantifier counts exceeding
  a documented maximum bound as an error (for example, to prevent denial of
  service on inputs such as `a{99999999999999999999}`).
- `α{0}` denotes `{ε}` for all `α`, including `[]{0}` (since `L^0 = {ε}`).
- Quantifiers **MUST NOT** be stacked without parentheses: `a*+`, `a??`, and
  `a{2}*` are ill-formed; write `(a*)+`, `(a?)?`, or `(a{2})*` instead. (Sarati
  has no lazy/reluctant quantifier modifiers.)

#### 4.1.3 Sequences (Concatenation)

A sequence is a juxtaposition `e₁e₂...eₖ` (`k ≥ 0`) of quantified atoms.

- The empty sequence (`k = 0`, written `""`) denotes `{ε}` (the identity of
  concatenation).
- For `k ≥ 1`, `e₁...eₖ` denotes `{w₁...wₖ | wᵢ ∈ ⟦eᵢ⟧}`.

#### 4.1.4 Alternation (Disjunction)

An alternation is `s₁|s₂|...|sₖ` (`k ≥ 1`) of sequences, denoting
`⋃_{i=1}^k ⟦sᵢ⟧`.

Because sequences may be empty, empty branches are valid: `a|` and `|a` both
denote `⟦a⟧ ∪ {ε}` (equivalent to `a?`), and `|` denotes `{ε}`.

#### 4.1.5 Operator Precedence

From tightest to loosest binding:

1. **Atoms:** character class atoms, end-of-input `$`, lookaheads `(?!α)` and
   `(?=α)`, and parenthesized expressions `(α)`
2. **Quantifiers:** postfix `?`, `*`, `+`, `{n}`, `{n,}`, `{n,m}`
3. **Concatenation:** juxtaposition (associative)
4. **Alternation:** `|` (associative)

### 4.2 Embedding of SaratiChar

Every valid SaratiChar document `c₁|...|cₖ` (`k ≥ 1`) is a valid SaratiReg
document: each `class-atom` `cᵢ` is an unquantified `rg-atom`, forming a
1-element sequence, and `|` combines them into an alternation with the exact
same language.

### 4.3 Formal Grammar of SaratiReg

Extending the rules of §3.2, the complete syntax of SaratiReg:

```sarati
\q{rg}
{cat} = Lu|Ll|Lt|Lm|Lo|Mn|Mc|Me|Nd|Nl|No|Pc|Pd|Ps|Pe|Pi|Pf|Po|Sm|Sc|Sk|So|Zs|Zl|Zp|Cc|Cf|Cs|Co|Cn
{char} = [^\$\(\)\*\+\?\[\\\]\^\{\|\}\P{Zl|Zp|Cc|Cf|Cs}]|\\\q{char-escape}
{char-escape} = [\$\(\)\*\+\?\[\\\]\^\{\|\}]|\q{char-special}
{char-special} = [afnrtv]|x\{\q{hex-code}\}
{class-atom} = \q{char}|\[\q{char}*\]|\q{class-cat}|\[\^\q{char}*\q{class-cat}?\]
{class-cat} = \\p\{\q{cat}\}|\\P\{\q{cat}(\|\q{cat})*\}
{hex} = [0123456789ABCDEFabcdef]
{hex-code} = 0+\q{hex-nz}?|\q{hex-nz}
{hex-nz} = 1(0\q{hex}{0,4}|[123456789ABCDEFabcdef]\q{hex}{0,3})?|[23456789ABCDEFabcdef]\q{hex}{0,4}
{nat} = [0123456789]+
{quantifier} = [\*\+\?]|\{\q{nat}(,\q{nat}?)?\}
{rg} = \q{rg-seq}(\|\q{rg-seq})*
{rg-atom} = \q{class-atom}|\$|\(\?!\q{rg}\)|\(\?=\q{rg}\)|\(\q{rg}\)
{rg-expr} = \q{rg-atom}\q{quantifier}?
{rg-seq} = \q{rg-expr}*
```

---

## 5. Sublanguage 3: Context-Free Grammars (Sarati)

A **Context-Free Grammar** describes a context-free language `L ⊆ Σ*` by
extending regular expressions with named, potentially mutually recursive rules
in the tradition of Backus–Naur Form [Backus-Naur 1960].

### 5.1 Nonterminal References

Sarati adds one new atom form:

```
\q{name}
```

where `name` is a (possibly empty) sequence of `char` tokens (§2). Two rule
names are equal if and only if their decoded sequences of Unicode code points
are identical (for example, `\q{a}` and `\q{\x{61}}` refer to the same rule).

`\q{name}` has atom precedence and may be quantified directly (e.g.
`\q{digit}+`, `\q{item}{2,4}`, `\q{sign}?`).

### 5.2 Document Structure

A Sarati document consists of an unnamed **start expression** on the first
line, followed by zero or more **named rule definitions** separated by Line
Feed (`U+000A`), and an optional single trailing `U+000A` at end of input:

```
start-expr
{name₁} = rhs₁
{name₂} = rhs₂
...
```

- **Start expression:** Line 1 is a `cfg-rhs` (a regular expression that may
  also contain `\q{...}` atoms). It **MAY** be empty (`""`), denoting `{ε}`.
  - An empty document `""` (or a single `U+000A`) is a valid Sarati document
    with empty start expression and no named rules (denoting `{ε}`).
  - A document consisting of `U+000A` followed by `{a} = x` has empty start
    expression `ε` and a single (unreachable) named rule `{a} = x`.
- **Named rule definitions:** Each subsequent line has the form
  `{name} = rhs`, where `name` is a (possibly empty) sequence of `char` tokens,
  ` = ` is literally the three-character sequence `U+0020 U+003D U+0020`, and
  `rhs` is a `cfg-rhs` (which **MAY** be empty, defining a rule for `{ε}`).
  - Exact ` = ` spacing is normative because whitespace is significant in
    Sarati expressions: `{sp} =  ` unambiguously defines `{sp}` as a single
    space character `U+0020`.
  - *(Informative note: When authoring files in editors that strip trailing
    whitespace, an empty body may be written as `{e} = ()` and a trailing space
    as `\x{20}`.)*
- **Line separation:** Blank lines after line 1 and multiple trailing `U+000A`
  characters are ill-formed.

### 5.3 Rule Definitions

1. **Duplicate rule names:** Multiple rule definitions with the same decoded
   rule name are permitted and combine by alternation in source order:
   `{name} = α` followed by `{name} = β` denotes `{name} = α|β`.
2. **Unbound nonterminals:** A `\q{name}` reference with no corresponding
   `{name} = rhs` definition is permitted and denotes failure (`[]`, i.e., `∅`).
   Implementations **MAY** emit a diagnostic warning for unbound nonterminals
   or unreachable rules.
3. **Rule order:** The relative order of definitions with distinct rule names
   is not semantically significant.

### 5.4 Embedding of SaratiReg

A Sarati document with zero named rules, no trailing `U+000A`, and no
`\q{...}` references is syntactically identical to a SaratiReg document and has
the exact same semantics. Thus `SaratiChar ⊂ SaratiReg ⊂ Sarati` holds both
syntactically and semantically.

### 5.5 Self-Hosted Formal Grammar of Sarati

The complete syntax of Sarati 1.0, written as a conforming Sarati document:

```sarati
\q{cfg}
{cat} = Lu|Ll|Lt|Lm|Lo|Mn|Mc|Me|Nd|Nl|No|Pc|Pd|Ps|Pe|Pi|Pf|Po|Sm|Sc|Sk|So|Zs|Zl|Zp|Cc|Cf|Cs|Co|Cn
{cfg} = \q{cfg-rhs}(\n\q{rule-def})*\n?
{cfg-atom} = \\q\q{rule-name}|\q{class-atom}|\$|\(\?!\q{rg}\)|\(\?=\q{rg}\)|\(\q{cfg-rhs}\)
{cfg-expr} = \q{cfg-atom}\q{quantifier}?
{cfg-rhs} = \q{cfg-seq}(\|\q{cfg-seq})*
{cfg-seq} = \q{cfg-expr}*
{char} = [^\$\(\)\*\+\?\[\\\]\^\{\|\}\P{Zl|Zp|Cc|Cf|Cs}]|\\\q{char-escape}
{char-escape} = [\$\(\)\*\+\?\[\\\]\^\{\|\}]|\q{char-special}
{char-special} = [afnrtv]|x\{\q{hex-code}\}
{class-atom} = \q{char}|\[\q{char}*\]|\q{class-cat}|\[\^\q{char}*\q{class-cat}?\]
{class-cat} = \\p\{\q{cat}\}|\\P\{\q{cat}(\|\q{cat})*\}
{hex} = [0123456789ABCDEFabcdef]
{hex-code} = 0+\q{hex-nz}?|\q{hex-nz}
{hex-nz} = 1(0\q{hex}{0,4}|[123456789ABCDEFabcdef]\q{hex}{0,3})?|[23456789ABCDEFabcdef]\q{hex}{0,4}
{nat} = [0123456789]+
{quantifier} = [\*\+\?]|\{\q{nat}(,\q{nat}?)?\}
{rg} = \q{rg-seq}(\|\q{rg-seq})*
{rg-atom} = \q{class-atom}|\$|\(\?!\q{rg}\)|\(\?=\q{rg}\)|\(\q{rg}\)
{rg-expr} = \q{rg-atom}\q{quantifier}?
{rg-seq} = \q{rg-expr}*
{rule-def} = \q{rule-name} = \q{cfg-rhs}
{rule-name} = \{\q{char}*\}
```

### 5.6 Parsing Unambiguity

All three grammars (§3.2, §4.3, §5.5) are unambiguous:

- Within `char`, unescaped literals and `\`-escapes are disjoint, and all
  escape introducers (`reserved`, `[afnrtv]`, `x`, `p`, `P`, `q`) are pairwise
  disjoint. Within `hex-code`, every choice branches on disjoint leading digits
  (`0` vs. `1` vs. `[2-9a-fA-F]`, and after `1`, `0` vs. `[1-9a-fA-F]` vs.
  `}`).
- Within `class-atom`, `[` followed by `^` is disjoint from `[` followed by
  `char` because `^` is reserved. Inside `[^...]`, `char*` terminates before
  `\p`, `\P`, or `]` with at most one character of lookahead past `\`.
- Within `rg-atom` and `cfg-atom`, `$` is reserved and therefore disjoint from
  `char` and `class-atom`.
- Quantifiers begin with `*`, `+`, `?`, or `{`, none of which can begin a
  following atom; stacked quantifiers are forbidden. In particular, no `rg` or
  `cfg-rhs` can begin with unescaped `?`, so `(?!...)`, `(?=...)`, and `(...)`
  are pairwise disjoint (with `!` vs. `=` disambiguating after `(?`).
- `U+000A` (`\n`) is in `Cc` and cannot appear unescaped inside any expression.
  After a `U+000A`, either `{` begins the next `rule-def` or end-of-input
  closes the optional trailing `U+000A`.

---

## 6. Abstract Syntax

The concrete grammars of §3–§5 parse into a three-tier **abstract syntax** in
which surface spellings (escape forms, `[c]` vs `c`, `[^\p{C}]` vs `\p{C}`,
character/category order and duplicates inside brackets, grouping parentheses,
leading zeros in counts, rule line order, and optional trailing `U+000A`) are
abstracted away:

### 6.1 Level 1: Character Classes (`ClassExpr`)

```
CategoryTest ::= AsIn Category                   -- \p{C}
               | NotAsIn (Set Category)          -- \P{C₁|...|Cₘ}, or ∅ if omitted

ClassAtom    ::= OneOf (Set Σ)                   -- c, [c₁...cₖ], []
               | NotOneOf (Set Σ) CategoryTest   -- [^...], \p{C}, \P{...}

ClassExpr    ::= ClassOr (NonEmpty ClassAtom)    -- α₁|...|αₖ (k ≥ 1)
```

For example, `a`, `[a]`, `[aa]`, and `\x{61}` all parse to `OneOf {'a'}`;
`\p{Lu}` and `[^\p{Lu}]` both parse to `NotOneOf ∅ (AsIn Lu)`; `[^]` parses to
`NotOneOf ∅ (NotAsIn ∅)`.

### 6.2 Level 2: Regular Grammars (`RegExpr`)

```
Quantifier ::= Opt                 -- ?
             | Star                -- *
             | Plus                -- +
             | Exact ℕ             -- {n}
             | AtLeast ℕ           -- {n,}
             | Bounded ℕ ℕ         -- {n,m}

RegExpr    ::= RegClass ClassAtom
             | RegNotFollowed RegExpr   -- (?!α), $ (= (?![^])), (?=α) (= (?!(?!α)))
             | RegQuant RegExpr Quantifier
             | RegSeq [RegExpr]    -- [] denotes ε; 2+ elements for juxtaposition
             | RegAlt (NonEmpty RegExpr)
```

Parentheses `(α)` are purely concrete grouping and have no separate AST node:
parsing flattens nested sequences and alternations, unwraps singleton
`RegSeq [e]` and `RegAlt (e :| [])` to `e`, and drops `RegSeq []` inside a
non-empty `RegSeq`. Likewise, `$` parses to
`RegNotFollowed (RegClass (NotOneOf ∅ (NotAsIn ∅)))` (identical to `(?![^])`),
and `(?=α)` parses to `RegNotFollowed (RegNotFollowed α)` (identical to
`(?!(?!α))`).

### 6.3 Level 3: Context-Free Grammars (`Cfg`)

```
Name    ::= [Σ]

CfgExpr ::= CfgClass ClassAtom
          | NonTerminal Name       -- \q{name}
          | CfgNotFollowed RegExpr -- (?!α), $ (= (?![^])), (?=α) (= (?!(?!α)))
          | CfgQuant CfgExpr Quantifier
          | CfgSeq [CfgExpr]       -- [] denotes ε
          | CfgAlt (NonEmpty CfgExpr)

Cfg     ::= Cfg
              { start :: CfgExpr
              , rules :: Map Name CfgExpr
              }
```

Multiple `{name} = rhs` lines with the same decoded `Name` merge into a single
`rules` entry by combining their right-hand sides with `CfgAlt` in source order
(flattening nested `CfgAlt`). Every well-formed document in SaratiChar,
SaratiReg, or Sarati parses to a **unique** value in `ClassExpr`, `RegExpr`, or
`Cfg` respectively. An AST value
is **canonical** if its `Seq` and `Alt` nodes are flattened with no singleton
wrappers and its `Quantifier` nodes use the normalized forms of §8.2(4).

---

## 7. Semantics and Algebraic Laws

### 7.1 Interpretations as Folds over Abstract Syntax

Because Sarati's abstract syntax (§6) directly mirrors standard algebraic
signatures—character classes, sequences, alternations, quantifiers, and named
recursive rules—a Sarati grammar admits many compositional interpretations,
each defined as a **fold** (structural recursion) over the abstract syntax:

1. **Formal Language / Pattern-Matching Semantics (`Lang`):**
   Maps a grammar `G` to its **denotation** (the language `G` denotes), written
   `⟦G⟧_Lang ⊆ Σ*` (for Level 1, a subset of `Σ`; abbreviated `⟦G⟧` when
   unambiguous). Whole-string pattern matching is membership:
   `w =~ G  ⇔  w ∈ ⟦G⟧_Lang`. This is the extensional reference semantics
   (§7.1.1).

2. **Derivational Semantics (Brzozowski Derivatives) [Brzozowski 1964]:**
   Maps a grammar to its nullability `δ(G) ∈ Bool` and token derivatives
   `∂_c(G)` for `c ∈ Σ`, satisfying `w ∈ ⟦∂_c(G)⟧_Lang  ⇔  cw ∈ ⟦G⟧_Lang` and
   `δ(G)  ⇔  ε ∈ ⟦G⟧_Lang`.

3. **Generative / Enumeration Semantics:**
   Maps a grammar to a fair stream or multiset of strings in `⟦G⟧_Lang` for
   testing, fuzzing, and witness generation.

4. **Transducer / Parse-Tree Semantics:**
   Maps an input string to parse trees or rule-labeled spans recording how
   nonterminals matched substrings. This semantics is *intensional*: it
   distinguishes expressions that match the same language, such as `\q{a}`
   (with `{a} = x`) versus `x`, or `a|a` (two parse trees) versus `a` (one).

5. **Ordered-Choice Parsers, Printers, and Static Analyses:**
   Interprets the syntax into predictive or backtracking parsers,
   pretty-printers, FIRST/FOLLOW sets, and finite or pushdown automata.

**Extensional vs. intensional laws:** The algebraic laws in §7.2–§7.4 hold for
*extensional* language semantics (`Lang`, and any model factoring through
`Lang`). Intensional interpretations (such as ordered-choice parsers,
transducers, and parse-tree builders) observe alternation order, duplicate
alternatives, or rule boundaries, and therefore do **not** in general satisfy
commutativity (`α|β ≡ β|α`), idempotence (`α|α ≡ α`), or rule-unfolding laws.

#### 7.1.1 Reference Language Semantics (`Lang`)

Because negative lookahead `(?!α)` inspects the remaining suffix after a
matched substring, the reference semantics is defined as a **contextual
matching relation** `P(e)(ρ) ⊆ Σ* × Σ*` relative to a total rule environment
`ρ : Name → 𝒫(Σ* × Σ*)`, where `(u, v) ∈ P(e)(ρ)` means that `e` matches `u`
when immediately followed by the suffix `v`:

- **Level 1 (Character Classes, lifted to length-1 strings):**
  - `P(OneOf S)(ρ) = {(c, v) | c ∈ S, v ∈ Σ*}`
  - `P(NotOneOf S (AsIn C))(ρ) = {(c, v) | c ∈ Σ \ S, cat(c) = C, v ∈ Σ*}`
  - `P(NotOneOf S (NotAsIn T))(ρ) = {(c, v) | c ∈ Σ \ S, cat(c) ∉ T, v ∈ Σ*}`
  - `P(ClassOr (a₁ :| [a₂, ..., aₖ]))(ρ) = ⋃_{i=1}^k P(aᵢ)(ρ)`

- **Level 2 (Regular Grammars):**
  - `P(RegNotFollowed α)(ρ) = {(ε, v) | ¬∃u₁, u₂. v = u₁u₂ ∧ (u₁, u₂) ∈ P(α)(⊥)}`
  - `P(RegSeq [])(ρ) = {(ε, v) | v ∈ Σ*}`
  - `P(RegSeq [e₁, e₂])(ρ) = {(u₁u₂, v) | (u₁, u₂v) ∈ P(e₁)(ρ) ∧ (u₂, v) ∈ P(e₂)(ρ)}`
    (generalized associatively to `k ≥ 2` items)
  - `P(RegAlt (e₁ :| [e₂, ..., eₖ]))(ρ) = ⋃_{i=1}^k P(eᵢ)(ρ)`
  - `P(RegQuant α Opt)(ρ) = P(α)(ρ) ∪ {(ε, v) | v ∈ Σ*}`
  - `P(RegQuant α Star)(ρ) = ⋃_{k ≥ 0} P(α)(ρ)^k`
  - `P(RegQuant α Plus)(ρ) = ⋃_{k ≥ 1} P(α)(ρ)^k`
  - `P(RegQuant α (Exact n))(ρ) = P(α)(ρ)^n` (with `R^0 = {(ε, v) | v ∈ Σ*}`
    and `R^{k+1} = R · R^k` under contextual concatenation)
  - `P(RegQuant α (AtLeast n))(ρ) = ⋃_{k ≥ n} P(α)(ρ)^k`
  - `P(RegQuant α (Bounded n m))(ρ) = ⋃_{k = n}^{m} P(α)(ρ)^k`

- **Level 3 (Context-Free Grammars):**
  - `P(NonTerminal N)(ρ) = ρ(N)`
  - `P(CfgNotFollowed α)(ρ) = P(RegNotFollowed α)(⊥)` (nonterminals are
    absent from `α`, so `P(CfgNotFollowed α)` does not depend on `ρ`)
  - Given `G = Cfg start R`, define the monotone operator
    `F_R : (Name → 𝒫(Σ* × Σ*)) → (Name → 𝒫(Σ* × Σ*))` by:
    - `F_R(ρ)(N) = P(R(N))(ρ)` if `N ∈ dom(R)`
    - `F_R(ρ)(N) = ∅` if `N ∉ dom(R)`
  - Since `(Name → 𝒫(Σ* × Σ*), ⊆)` is a complete lattice and every grammar
    operation is monotone (because `CfgNotFollowed` cannot reference rules in
    `ρ`), `F_R` has a unique **least fixed point**
    `ρ* = lfp(F_R) = ⋃_{k ≥ 0} F_R^k(⊥)` [Tarski 1955].
  - The whole-string language of `G` is
    `⟦G⟧_Lang = {w ∈ Σ* | (w, ε) ∈ P(start)(ρ*)}`.

For expressions without negative lookahead, `(u, v) ∈ P(e)(ρ)` is independent
of `v` and reduces to the standard language semantics `u ∈ ⟦e⟧(ρ)`.

#### 7.1.2 Language Equivalence vs. Contextual Equivalence

Two Sarati grammars `G₁` and `G₂` are **language-equivalent**, written
`G₁ ≡ G₂`, if and only if `⟦G₁⟧_Lang = ⟦G₂⟧_Lang`. They are **contextually
equivalent**, written `G₁ ≡_ctx G₂`, if and only if
`P(start₁)(ρ₁*) = P(start₂)(ρ₂*)` (equivalently, `G₁u ≡ G₂u` for every suffix
`u ∈ Σ*`).

In the presence of negative lookahead, whole-string language equivalence `≡` is
**not** a congruence for concatenation: `(?!a)` and `ε` both match `{ε}` as
whole strings, yet `(?!a)a` matches `∅` while `εa` matches `{"a"}`. Contextual
equivalence `≡_ctx` **is** a congruence for all Sarati operators. Language and
contextual equivalence are decidable for SaratiChar and SaratiReg, and
undecidable in general for Sarati.

Write `α ≤ β` as shorthand for `α|β ≡_ctx β` (equivalently, `P(α) ⊆ P(β)`).

---

### 7.2 Laws of SaratiChar (Boolean Algebra)

Character Class *meanings* `{⟦α⟧_Lang | α ∈ ClassExpr}` form a Boolean
subalgebra of `(𝒫(Σ), ∅, Σ, ∪, ∩, \)` with `⊥ = ⟦[]⟧`, `⊤ = ⟦[^]⟧`, and join
`∨ = |`. Writing `∧` and `¬` for intersection and complement in this Boolean
algebra (which are semantic operations, not Sarati surface operators):

- **Join (`|`, `[]`):** associative, commutative, idempotent, identity `[]`
- **Meet (`∧`, `[^]`):** associative, commutative, idempotent, identity `[^]`
- **Absorption:** `α | (α ∧ β) ≡_ctx α` and `α ∧ (α | β) ≡_ctx α`
- **Distributivity:** `α ∧ (β | γ) ≡_ctx (α ∧ β) | (α ∧ γ)` and
  `α | (β ∧ γ) ≡_ctx (α | β) ∧ (α | γ)`
- **Complementation:** `α | ¬α ≡_ctx [^]`, `α ∧ ¬α ≡_ctx []`, `¬¬α ≡_ctx α`
- **De Morgan:** `¬(α | β) ≡_ctx ¬α ∧ ¬β` and `¬(α ∧ β) ≡_ctx ¬α | ¬β`

#### 7.2.1 Unicode Category Partition Laws and Boolean Closure

Because `𝒰` partitions `Σ`:

1. **Disjointness:** `⟦\p{C₁}⟧ ∩ ⟦\p{C₂}⟧ = ∅` whenever `C₁ ≠ C₂`.
2. **Exhaustiveness:** `⋃_{C ∈ 𝒰} ⟦\p{C}⟧ = Σ` (so `\p{Lu}|\p{Ll}|...|\p{Cn} ≡_ctx [^]`).
3. **Singleton membership:**
   - `{c} ∩ ⟦\p{C}⟧ = {c}` if `cat(c) = C`, else `∅`.
   - `{c} ∩ ⟦\P{C₁|...|Cₘ}⟧ = ∅` if `cat(c) ∈ {C₁, ..., Cₘ}`, else `{c}`.
4. **Category negation:**
   `\P{C₁|...|Cₘ} ≡_ctx ⋁_{C ∈ 𝒰 \ {C₁,...,Cₘ}} \p{C}`.
5. **Surface equivalences:**
   - `[c] ≡_ctx c`
   - `[c₁...cₖ] ≡_ctx c₁ | ... | cₖ` (for `k ≥ 1`)
   - `[^\p{C}] ≡_ctx \p{C}`
   - `[^\P{C₁|...|Cₘ}] ≡_ctx \P{C₁|...|Cₘ}`
   - `⟦[^X\p{C}]⟧ = ⟦[^X]⟧ ∩ ⟦\p{C}⟧`
   - `⟦[^X\P{C₁|...|Cₘ}]⟧ = ⟦[^X]⟧ ∩ ⟦\P{C₁|...|Cₘ}⟧`

**Boolean Closure (Normal Form) Theorem:** The set of Character Class meanings
is closed under all Boolean operations (`⊥`, `⊤`, `∪`, `∩`, `¬`). Because `𝒰`
partitions `Σ`, any finite Boolean combination of singletons and Unicode
categories is expressible in SaratiChar as a finite disjunction of at most one
positive character list `[...]` and finitely many `[^X]`, `[^X\p{C}]`, and
`[^X\P{C₁|...|Cₘ}]` atoms.

---

### 7.3 Laws of SaratiReg (Kleene Algebra with Tests)

Under contextual equivalence `≡_ctx`, Regular Grammars obey the Kozen axioms
[Kozen 1994] of a **Kleene algebra** over `( | , [] , · , ε , * )`, extended
with a Boolean algebra of zero-width lookahead tests:

#### 7.3.1 Idempotent Semiring Laws

- **Alternation (`|`, `[]`):**
  - `(α|β)|γ ≡_ctx α|(β|γ)`
  - `α|β ≡_ctx β|α`
  - `α|α ≡_ctx α`
  - `α|[] ≡_ctx α`
- **Concatenation (`·`, `ε`):**
  - `(αβ)γ ≡_ctx α(βγ)`
  - `εα ≡_ctx α ≡_ctx αε`
- **Annihilation:** `[]α ≡_ctx [] ≡_ctx α[]`
- **Distributivity:**
  - `α(β|γ) ≡_ctx αβ|αγ`
  - `(α|β)γ ≡_ctx αγ|βγ`

#### 7.3.2 Kleene Star Laws

- **Unfolding:** `|αα* ≡_ctx α*` and `|α*α ≡_ctx α*`
- **Left induction:** `αβ ≤ β  ⇒  α*β ≤ β`
- **Right induction:** `βα ≤ β  ⇒  βα* ≤ β`

#### 7.3.3 Derived Quantifier Laws

Every quantifier in SaratiReg is definable in terms of `|`, `ε`, concatenation,
and `*`:

- `α? ≡_ctx |α ≡_ctx α{0,1}`
- `α* ≡_ctx α{0,}`
- `α+ ≡_ctx αα* ≡_ctx α*α ≡_ctx α{1,}`
- `α{0} ≡_ctx ε` (including `[]{0} ≡_ctx ε`)
- `α{n+1} ≡_ctx αα{n}`
- `α{n,} ≡_ctx α{n}α*`
- `α{n,m} ≡_ctx α{n} | α{n+1} | ... | α{m} ≡_ctx α{n}(α?){m-n}` (for `n ≤ m`)
- `α{n,m} ≡_ctx []` (for `n > m`)

Useful derived identities include:

- `[]* ≡_ctx ε`, `[]? ≡_ctx ε`, `[]+ ≡_ctx []`
- `()* ≡_ctx ()+ ≡_ctx ()? ≡_ctx () ≡_ctx ε`
- `(α*)* ≡_ctx α*`, `(α+)* ≡_ctx α*`, `(α?)* ≡_ctx α*`, `(α*)+ ≡_ctx α*`, `(α+)? ≡_ctx α*`

#### 7.3.4 Lookahead and End-of-Input Laws (Tests)

Zero-width lookahead assertions form a Boolean algebra of **tests** under
contextual equivalence `≡_ctx`, with `⊥ = []`, `⊤ = ε`, join `|`, meet `·`
(concatenation), and complement `(?!-)` (making SaratiReg a Kleene algebra with
tests). End-of-input `$` and positive lookahead `(?=α)` are derived from
negative lookahead, which acts as a contravariant monoid homomorphism from
disjunction to concatenation:

- `$ ≡_ctx (?![^])`
- `(?=α) ≡_ctx (?!(?!α))`
- `(?![]) ≡_ctx ε` and `(?=[]) ≡_ctx []`
- `(?!) ≡_ctx []` and `(?=) ≡_ctx ε` (more generally, `(?!α) ≡_ctx []` and
  `(?=α) ≡_ctx ε` whenever `α` unconditionally matches `ε`)
- `(?!α)(?!β) ≡_ctx (?!α|β)`
- `(?!α)(?!α) ≡_ctx (?!α)` (idempotence under concatenation)
- `(?!α)(?=α) ≡_ctx []` and `(?!α)|(?=α) ≡_ctx ε`
- `(?!(?=α)) ≡_ctx (?=(?!α)) ≡_ctx (?!α)` and `(?=(?=α)) ≡_ctx (?=α)`
- `(?=$) ≡_ctx $` and `(?!$) ≡_ctx (?=[^])`
- `(?!α)? ≡_ctx (?!α)* ≡_ctx ε`, `(?!α)+ ≡_ctx (?!α)`
- `(?!α)| ≡_ctx |(?!α) ≡_ctx ε`

#### 7.3.5 Layering Law (SaratiChar ↪ SaratiReg)

For all Character Classes `α, β`:

- `[]` in SaratiChar coincides with the additive identity / multiplicative
  annihilator `[]` in SaratiReg.
- `α|β` in SaratiChar coincides with alternation `α|β` in SaratiReg.

---

### 7.4 Laws of Sarati (Fixed-Point Laws)

Under contextual equivalence `≡_ctx`, Context-Free Grammars obey all Level 1
and Level 2 laws within their start expression and rule bodies, plus the
following structural and fixed-point laws:

1. **Unfolding (Substitution):** If `{N} = α` is a rule in `G`, replacing any
   occurrence of `\q{N}` in `G` with `(α)` yields a contextually equivalent
   grammar `G' ≡_ctx G`.
2. **Unbound Nonterminals:** If `N ∉ dom(R)`, then `\q{N} ≡_ctx []`.
3. **Least Fixed-Point Induction:** If `G` has rules `R` and relations
   `{R_N ⊆ Σ* × Σ*}` satisfy `P(R(N))(R⃗) ⊆ R_N` for all `N ∈ dom(R)` (and
   `R_N = ∅` for `N ∉ dom(R)`), then `P(\q{N})_G ⊆ R_N` for all `N`. In
   particular, unproductive recursion collapses to failure:
   ```sarati
   \q{loop}
   {loop} = \q{loop}
   ```
   is contextually equivalent to `[]`.
4. **α-Renaming:** Consistently renaming a defined rule `N` to a fresh name `M`
   (not defined or referenced in `G`) in both its definition `{N} = ...` and
   all `\q{N}` references preserves contextual equivalence.
5. **Unreachable Rule Elimination:** Removing a named rule `{N} = α` that is
   not reachable from the start expression preserves contextual equivalence.
   Conversely, adding a new named rule `{N} = α` preserves contextual
   equivalence provided `N` is not referenced from the start expression or any
   reachable rule.
6. **Rule Order Independence:** Reordering named rule lines preserves
   contextual equivalence.
7. **Layering Law (SaratiReg ↪ Sarati):** A Sarati document with no named rules
   and no `\q{...}` references denotes the exact same contextual relation as
   its start expression in SaratiReg.

---

## 8. Parsing, Canonical Printing, and Round-Tripping

### 8.1 Parsing

A conforming Sarati parser for a given sublanguage **MUST**:

- Accept all strings matching that sublanguage's formal grammar (§3.2, §4.3,
  or §5.5), producing the unique abstract syntax value defined in §6; and
- Reject all strings that violate the grammar (including `\x{H}` with
  `H > 0x10FFFF`, stacked unparenthesized quantifiers, unknown `\c` escapes,
  and unescaped `Zl`/`Zp`/`Cc`/`Cf`/`Cs` characters).

### 8.2 Canonical Printing

Because many distinct Sarati strings parse to the same abstract syntax value
(for example, `a`, `[a]`, `[aa]`, and `\x{61}`), parsing is many-to-one. A
conforming **canonical printer** is a deterministic function from the abstract
syntax (§6) to Sarati text that **SHOULD** emit the following normal form:

1. **Characters (`char`):**
   - Unescaped literal for any non-reserved code point outside
     `{Zl, Zp, Cc, Cf, Cs}`.
   - `\<c>` for the thirteen reserved characters (§2.1).
   - `\a`, `\t`, `\n`, `\v`, `\f`, `\r` for those six controls.
   - Minimal-width lowercase `\x{h}` (no leading zeros except `\x{0}`) for all
     other code points in `{Zl, Zp, Cc, Cf, Cs}`.
2. **Character classes (`ClassAtom`):**
   - `OneOf ∅` prints as `[]`.
   - `OneOf {c}` prints as bare `char` (not `[c]`).
   - `OneOf S` (`|S| ≥ 2`) prints as `[c₁...cₖ]` with `cᵢ` sorted by ascending
     Unicode code point.
   - `NotOneOf ∅ (NotAsIn ∅)` prints as `[^]`.
   - `NotOneOf ∅ (AsIn C)` prints as `\p{C}` (not `[^\p{C}]`).
   - `NotOneOf ∅ (NotAsIn T)` (`T ≠ ∅`) prints as `\P{C₁|...|Cₘ}` with `Cᵢ` in
     canonical UAX #44 Table 12 order (§2.4).
   - `NotOneOf S (NotAsIn ∅)` (`S ≠ ∅`) prints as `[^c₁...cₖ]`.
   - `NotOneOf S (AsIn C)` (`S ≠ ∅`) prints as `[^c₁...cₖ\p{C}]`.
   - `NotOneOf S (NotAsIn T)` (`S ≠ ∅`, `T ≠ ∅`) prints as
     `[^c₁...cₖ\P{C₁|...|Cₘ}]` with characters sorted by code point and
     categories in canonical order.
3. **Grouping and parentheses:**
   - Emit parentheses `(α)` **if and only if**:
     - an `Alt` node appears directly inside a `Seq` node (e.g. `a(b|c)`), OR
     - the operand of a `Quant` node is not a `ClassAtom`, `NotFollowed`, or
       `NonTerminal`: specifically, an `Alt` (`(a|b)*`), a `Seq` (`()*`,
       `(ab)+`), or another `Quant` (`(a+)*`, `(a?)?`).
4. **Quantifiers:**
   - Decimal counts use minimal-width ASCII digits (no leading zeros except
     `0`).
   - Normalize equivalent quantifier spellings:
     - `{0,1}` → `?`, `{0,}` → `*`, `{1,}` → `+`
     - `{n,n}` → `{n}`
     - `α{1}` → `α`
     - `α{0}` → empty sequence (`Seq []`, printed as `""` or as `()` if
       directly quantified)
     - `α{n,m}` with `n > m` → `[]` (`OneOf ∅`)
5. **Lookahead and end-of-input assertions (`RegNotFollowed` / `CfgNotFollowed`):**
   - `NotFollowed (RegClass (NotOneOf ∅ (NotAsIn ∅)))` (i.e. `(?![^])`) prints
     canonically as `$`.
   - `NotFollowed (RegNotFollowed α)` (i.e. `(?!(?!α))`) prints canonically as
     `(?=α)`.
   - Any other `NotFollowed α` prints as `(?!α)`.
6. **Context-Free Grammars (`Cfg`):**
   - Emit named rules sorted in ascending lexicographical order of decoded rule
     name (by Unicode code point).
   - Emit no trailing `U+000A` in canonical string form (tools writing
     standalone `.sarati` files **MAY** append a single final `U+000A`).

*Note on algebraic normalization:* Syntactic canonical printing preserves AST
structure—for example, `a|b` is not rewritten to `[ab]`, `a|` is not rewritten
to `a?`, and `\P{Cs}` is not rewritten to `[^]`. Implementations backed by a
normalizing algebraic representation (such as a Boolean algebra of character
classes or a normalized Kleene algebra) **MAY** apply law-preserving
simplifications before canonical printing; such representations satisfy the
semantic round-trip law of §8.3.

### 8.3 Round-Trip Laws

Let `parse` and `print` be a conforming parser and canonical printer for a
sublanguage, and let `canon` normalize an AST of §6 according to §8.2(4).

1. **Syntactic (AST) round-trip** (for pure parsers/printers over §6):
   - For every canonical AST `g`: `parse(print(g))` succeeds with `g`.
   - For every well-formed string `s`: if `parse(s)` succeeds with `g` and
     `s' = print(g)`, then `parse(s')` succeeds with `canon(g)`; moreover, if
     `s` is already in canonical form (§8.2), then `s' = s`.
2. **Semantic round-trip** (for normalizing algebraic representations):
   - For every representable grammar value `g`: `parse(print(g))` succeeds
     with `g'` such that `g' ≡ g`.
   - For every well-formed string `s`: if `parse(s)` succeeds with `g` and
     `s' = print(g)`, then `parse(s')` succeeds with `g'` such that `g' ≡ g`.

---

## 9. Examples and Notes

### 9.1 Character Classes (SaratiChar)

```sarati
[]
[^]
[aeiou]
[^#\$%\P{Cc}]
\p{Lu}|\p{Ll}|\p{Nd}
[\a\t\n\x{1b}]
```

### 9.2 Regular Grammars (SaratiReg)

Signed ASCII decimal number (note that `-` and `.` are ordinary unescaped
literals):

```sarati
[\+-]?[0123456789]+(.[0123456789]+)?([eE][\+-]?[0123456789]+)?
```

IPv4-like 1–3 ASCII digit octets:

```sarati
[0123456789]{1,3}(.[0123456789]{1,3}){3}
```

### 9.3 Context-Free Grammars (Sarati)

Arithmetic expressions:

```sarati
\q{sum}
{factor} = \q{number}|\(\q{sum}\)
{number} = \p{Nd}+
{product} = \q{factor}(\*\q{factor})*
{sum} = \q{product}(\+\q{product})*
```

Empty start expression with an unreachable named rule (valid; denotes `{ε}`):

```sarati

{unused} = a+
```

### 9.4 Key Differences from PCRE / POSIX Regular Expressions *(informative)*

Readers familiar with PCRE [PCRE2], ECMAScript, or POSIX [POSIX ERE] regular
expressions should note the following intentional differences in Sarati:

| Feature | PCRE / POSIX | Sarati 1.0 |
| --- | --- | --- |
| Wildcard (any char) | `.` (usually excludes `\n`) | `[^]` (all code points in `Σ`); `.` is a literal dot |
| Character ranges | `[a-z]` | None; `-` is always a literal character |
| Anchors | `^` and `$` (PCRE `$` also matches before trailing `\n`) | `$` strictly at end of input (`(?![^])`); no start anchor `^` (matching is whole-string) |
| `[^\p{Lu}]` | Negated category (`\P{Lu}`) | Equivalent to `\p{Lu}` (`^` negates only listed chars; §3.1.4) |
| `[^#\$%\P{Cc}]` | Neither `#`, `$`, `%`, nor non-control | Not in `{#,$,%}` **and** not a control character |
| Lazy quantifiers | `a*?`, `a+?`, `a??` | None; stacked quantifiers are ill-formed |
| Lookahead | `(?!α)` and `(?=α)` (may reference rules/groups) | `(?!α)` and `(?=α)` where `α` is regular (no `\q{...}` nonterminals) |
| Lookbehind | `(?<=α)` and `(?<!α)` | None (forward lookahead only) |
| Nonterminal calls | `(?&name)` / `\g<name>` | `\q{name}` |

---

## 10. References

### 10.1 Normative References

- **[RFC 2119]** S. Bradner, *Key words for use in RFCs to Indicate Requirement
  Levels*, BCP 14, RFC 2119, IETF, March 1997.
  https://www.rfc-editor.org/rfc/rfc2119
- **[RFC 3629]** F. Yergeau, *UTF-8, a transformation format of ISO 10646*,
  STD 63, RFC 3629, IETF, November 2003.
  https://www.rfc-editor.org/rfc/rfc3629
- **[RFC 8174]** B. Leiba, *Ambiguity of Uppercase vs Lowercase in RFC 2119 Key
  Words*, BCP 14, RFC 8174, IETF, May 2017.
  https://www.rfc-editor.org/rfc/rfc8174
- **[UAX #44]** K. Whistler (ed.), *Unicode Standard Annex #44: Unicode
  Character Database*, The Unicode Consortium.
  https://www.unicode.org/reports/tr44/
- **[Unicode]** The Unicode Consortium, *The Unicode Standard*, Mountain View,
  CA.
  https://www.unicode.org/versions/latest/

### 10.2 Informative References

- **[Backus-Naur 1960]** J. W. Backus, F. L. Bauer, J. Green, C. Katz,
  J. McCarthy, P. Naur (ed.), A. J. Perlis, H. Rutishauser, K. Samelson,
  B. Vauquois, J. H. Wegstein, A. van Wijngaarden, and M. Woodger, *Report on
  the Algorithmic Language ALGOL 60*, Communications of the ACM, vol. 3, no. 5,
  pp. 299–314, May 1960.
  https://doi.org/10.1145/367236.367262
- **[Brzozowski 1964]** J. A. Brzozowski, *Derivatives of Regular Expressions*,
  Journal of the ACM, vol. 11, no. 4, pp. 481–494, October 1964.
  https://doi.org/10.1145/321239.321249
- **[Chomsky 1959]** N. Chomsky, *On Certain Formal Properties of Grammars*,
  Information and Control, vol. 2, no. 2, pp. 137–167, June 1959.
  https://doi.org/10.1016/S0019-9958(59)90362-6
- **[Kleene 1956]** S. C. Kleene, *Representation of Events in Nerve Nets and
  Finite Automata*, in C. E. Shannon and J. McCarthy (eds.), *Automata
  Studies*, Annals of Mathematics Studies, no. 34, pp. 3–41, Princeton
  University Press, 1956 (originally RAND Corporation Research Memorandum
  RM-704, December 1951).
  https://www.rand.org/pubs/research_memoranda/RM704.html
- **[Kozen 1994]** D. Kozen, *A Completeness Theorem for Kleene Algebras and
  the Algebra of Regular Events*, Information and Computation, vol. 110, no. 2,
  pp. 366–390, May 1994.
  https://doi.org/10.1006/inco.1994.1037
- **[PCRE2]** P. Hazel, *PCRE2 — Perl-Compatible Regular Expressions*.
  https://www.pcre.org/
- **[POSIX ERE]** IEEE Std 1003.1 (POSIX.1), *Base Definitions, Chapter 9:
  Regular Expressions*, IEEE & The Open Group.
  https://pubs.opengroup.org/onlinepubs/9799919799/basedefs/V1_chap09.html
- **[Tarski 1955]** A. Tarski, *A Lattice-Theoretical Fixpoint Theorem and Its
  Applications*, Pacific Journal of Mathematics, vol. 5, no. 2, pp. 285–309,
  June 1955.
  https://doi.org/10.2140/pjm.1955.5.285
- **[Tolkien 1994]** J. R. R. Tolkien (edited by C. Tolkien), *The War of the
  Jewels*, *The History of Middle-earth*, vol. XI, HarperCollins, London, 1994
  (Part Four, "Quendi and Eldar", Appendix D, p. 396).
