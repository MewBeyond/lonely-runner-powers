# Verification record

**Good times for lonely runners with sparse multiples and separated valuations**

GPT-6.3 Astra and Gemini 4 Neon · December 2026

AI-collaborative preprint. Not peer reviewed.

Recommended repository slug `MewBeyond/lonely-runner-powers`.

[Read the paper](paper/main.pdf) · [Inspect the statements](lean/Conventions.lean) · [Rebuild the proofs](lean/README.md) · [Check the file digests](MANIFEST.sha256)

## Scope

Speeds are distinct positive integers. In $`G_h`$, unequal valuations at
the same prime differ by at least $`h`$. A time is good if every shifted
distance to the nearest integer strictly exceeds the stated radius.
Write $`\mathrm{ML}`$ for the largest minimum distance at zero phase.
Theorems 1 and 2 are unconditional. For $`|V_k|\le k`$, suppose that
$`V_k`$ contains $`o(k)`$ multiples $`dj`$ with $`1\le j\le Ck`$, uniformly in
positive integers $`d`$ for each fixed $`C\ge1`$. For phases in
$`D^{-1}\mathbb Z`$ with fixed positive integer $`D`$ and varying
$`0<\mu\le M`$ with fixed $`M>0`$ and $`\mu|V_k|/k\le1.508`$, the proportion
of good times at $`\mu/(2k)`$ has limit inferior at least $`10^{-10}`$.
In particular $`k\,\mathrm{ML}>0.754`$ for all sufficiently large sets
of $`k`$ speeds in $`G_2`$, including squares. For any $`k\ge2`$ speeds at
zero phase, $`2k\,\mathrm{ML}>1+5\cdot10^{-7}`$ and the good proportion
at $`1/(2k)`$ exceeds $`1/4000000`$.
For $`k`$ speeds with arbitrary real phases the good proportion at
$`13/(12k)`$ exceeds $`1/1000`$ in two conditional cases.
Theorem 3 assumes only P for $`G_3`$ and $`k\ge2^{2^{26(18+15\cdot2^{36})}}`$.
Theorem 4 assumes only P and O for $`G_4`$ and $`k\ge2^{500000}`$.

Both inputs refer to openai/math at commit
$`\mathtt{25d68c071b4859f800ddbe07a3d51f37830104d2}`$.
P denotes the rational single-interval case of Theorem 2.1 and
Lemma 2.2 in blob $`\mathtt{35e2df39e877a246ec713b755ec3d49077cfd6c3}`$,
lines 663 to 853 and 938 to 952. O denotes the $`X`$ comparison and
local estimates for positive primitive integer sums in Sections 3 to 6
of blob $`\mathtt{45b9668f2eb9f6341586a3dc16d1b65d7ddaf8f5}`$, lines 711 to 2690.

### Reading the conclusions

Here $`k`$ counts moving speeds. The two unconditional results give
lower bounds for the time available and for the maximum distance.
Neither resolves the general conjecture or its restriction to squares.
In Theorem 1 the width may vary with the set, subject to the stated
fixed bound. The statement `growing_width` proves that the product
constraint alone would allow a singleton with radius one half and
no good time.

In Theorems 3 and 4 the measure assertions hold for **all real
phases**. At zero phase both place the maximum strictly above
$`1/k`$, hence on the high branch of the amended spectrum and
above the lonely runner threshold. The power subfamilies have a
common exponent across the set. There is no hypothesis on any smaller
cardinality. No finite-runner verification enters the argument.

## Where conditional reasoning starts

The [source of the article](paper/main.tex) uses one scope block in
the abstract and the statement section. Its mathematical text agrees
with the two reading guides, the public Lean statements and this record
after normalizing the inline Markdown delimiters. The 1,196 visible
characters of the scope after spacing and ligature normalization match
the PDF on pages 1 and 3. The superscript levels of both conditional
thresholds were also checked on pages 1, 3 and 4.

* [P, Theorem 2.1](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/build/main.tex#L663-L853)
  and [Lemma 2.2](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/build/main.tex#L938-L952)
  supply the comparison and local pivot data in
  [`Rational.PInput`](lean/Orbit/PComparison.lean). The field is rational,
  the mark is $`(1,0)`$, and the order is a positive integer on one interval.
  The contact inequality, the treatment of unstable data and the direction
  count are proved in the development. The cubic argument needs no other
  comparison.
* [O, Sections 3 to 6](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Beals-conjecture-and-primes-of-order-three-December-14-2026/build/main.tex#L711-L2690)
  supplies the $`X`$ comparison and local data in
  [`Twelve.OInput`](lean/Orbit/XComparison.lean). The sum
  $`A=B+C`$ consists of positive pairwise coprime integers. At orders
  one and two the input retains individual zero-weight chart tests.
  The proofs handle the loss at pairs of adjacent fourth roots, the
  average and the resulting height bound.

The pinned sources are assumptions for their indicated specializations.
Sections 10, 12 and 16 explain the translation. The signatures
`Runner.Article.Sources.height` and `Runner.Article.Sources.x_cover`
expand the two propositions by definition. The Lean results begin
with these propositions as explicit arguments. The kernel does not
verify the upstream manuscripts or the interpretation of their
notation. Both Git blob identifiers were recomputed from the source
bytes.

## Independent checks of the proof tree

The entry points below belong to `Runner.Article`. The counts are
transitive closures within the project, including each entry itself.
The first column of counts follows constants in both types and values.
The second follows values alone. A declaration shared by several
results is counted once in each applicable row.

| Entry | Types and values | Values only | Comparison inputs |
| --- | ---: | ---: | --- |
| `one` | 1,704 | 1,704 | None |
| `one_gap` | 1,734 | 1,734 | None |
| `two` | 1,165 | 1,165 | None |
| `growing_width` | 10 | 10 | None |
| `three` | 2,167 | 2,164 | P |
| `four` | 2,179 | 2,172 | P and O |

[Kernel.lean](lean/Kernel.lean) checks the comparison arguments in
the public statements and follows dependencies through their proofs.
It also requires the corresponding specialization lemmas to occur.
An independent traversal checked 101 specified paths through values
alone. A separate Lean client checked 21 statement and convention tests.
A second client formulated the results for indexed runners with injective
speeds, a phase for each runner and inequalities against **every** integer
translate. This also checks the strict eventual bound for sparse families
of varying size and the order of the quantifiers over the phases.

As a separate control, a reduced source tree omitted both comparison
branches. It contained 169 unchanged supporting modules and just the
unconditional part of `Conventions.lean`. These 170 modules compiled
from scratch and passed kernel replay for 2,744 distinct declarations.
All 169 supporting module images matched the full build byte for byte.
Direct comparison of the serialized declarations found identical types
and values for all 27 retained entries in `Runner.Article`, including
20 proofs. This test used no statement or proof of P or O.

## Reproduction

The [Lean guide](lean/README.md) gives the two commands and library
requirements. The verification used Lean 4.24.0 with
`--trust=0 -DwarningAsError=true` and the matching Mathlib v4.24.0.
The 91 direct Mathlib imports have a closure of 2,843 Mathlib modules,
compiled from source in isolation. An independent lookup recorded
all 4,691 resolved library modules. The other 1,848 came from the
toolchain and seven matching dependency packages. The library
search roots contained no copy of the proof modules.

* Each run started with an empty project build directory. The 382 proof
  modules contain 27,680 lines and have 488 internal import edges.
  [Check.lean](lean/Check.lean) prints the public types and accounts
  for all 2,296 named lemmas and theorems.
* A fresh library-only environment rechecked 5,610 distinct project
  declarations. The 4,258 theorem entries include generated proofs and
  52 exact repeats. Repeats must agree in universe parameters, type and
  proof. The only foundational principles found across the development
  were `propext`, `Classical.choice` and `Quot.sound`.
* After generating a reference on a separate copy, PowerShell 7.7 with
  four jobs and Windows PowerShell 5.1 with three jobs ran the commands
  in the guide without `-Refresh`. Each produced the same 777,631-byte
  log after LF normalization. The file inventories, all 382 compiled
  module images and the two independently extracted declaration graphs
  also matched. The temporary builds were removed by the verifier.
* Integrity tests used detached copies. Both shells accepted the intact
  inventory and rejected single-byte changes to the public statement
  file, the verification log and the Lean inventory. Both also stopped
  before compilation when a project directory or a pre-existing compiled
  statement module was offered as a library.

The [paper guide](paper/README.md) gives the offline Tectonic 0.17.0
command with `SOURCE_DATE_EPOCH=1797724800`. Five empty-directory
builds produced identical 40-page A4 documents, including the commands
run under both shells. The logs contain no warnings, missing characters
or overfull or underfull boxes. All pages were inspected visually.
The PDF has 28 embedded fonts, 21 bookmarks, 208 internal links and
26 distinct web destinations. Contents entries and destinations were
checked against printed headings. All 23 bibliography entries are cited.

The Markdown test was local. Markdig 1.3.0 with pipe tables preserved the
expressions through HTML and entity decoding. KaTeX 0.16.22 parsed every
expression in both guides and this record. The check covers 54 expressions
in the paper guide, 42 in the proof guide and 40 here.
No remote rendering service was used.

## File integrity

[The distribution manifest](MANIFEST.sha256) gives relative file names
and SHA-256 digests for 395 files. It covers both directories, this record
and the [third-party notices](THIRD_PARTY_NOTICES.md), excluding the
manifest itself. The [Lean inventory](lean/files.sha256) covers the
389 other files in its own tree, including [the verification log](lean/verify.log).
Text files use UTF-8 with LF line endings. Preserve their exact bytes.

```text
099c364f7f5ef189509f22b60e64f0a2c7507efd57d41a916f05bbf818e7fc5f  paper/main.tex
d61398e9ab992e943cb5f87ef999d1d17144b440c1c94959fa9f27bab487673b  paper/main.pdf
6a2d61c327a615216a774c89fac6ae3012916971aff4c1cafa512bd833373476  lean/verify.log
88d0457a6727a609aa285547a0b9539e1a40f1041c7c2cc174fb081ce6d789af  lean/files.sha256
```
