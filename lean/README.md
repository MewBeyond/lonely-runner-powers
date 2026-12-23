# Good times for lonely runners · Lean 4.24.0

[Conventions.lean](Conventions.lean) gives the four results in the namespace
`Runner.Article`. It connects the proof definitions to Lebesgue measure on
the half-open unit interval, the infimum over integer translates, the
maximum over one period, floored progression lengths and `padicValNat`.
The [paper](../paper/main.pdf) explains the arguments.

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

For clarity, `proportion S c b` accepts the radius directly. The internal
`survival k S c x` accepts the rescaled diameter. For positive $`k`$ the
checked identity is

```math
\begin{aligned}
\mathrm{survival}(k,S,c,x)
&=\mathrm{proportion}\!\left(S,c,\frac{x}{2k}\right)\\
&=\mathrm{meas}\left\{t\in[0,1):
  \forall v\in S,\ \forall n\in\mathbb Z,\
  |vt-c_v-n|>\frac{x}{2k}\right\}.
\end{aligned}
```

| Result in `Runner.Article` | Supporting declaration in `Runner` | Comparison arguments |
| --- | --- | --- |
| `one` | [sparse_survival](Orbit/Sparse.lean) | None |
| `one_gap` | [gap_two, square_speeds](Orbit/Squares.lean) | None |
| `two` | [uniform_survival, uniform_turn, uniform_gap](Orbit/Uniform.lean) | None |
| `three` | [cubic_survival, cubes](Orbit/PowerSpeeds.lean) | `Rational.PInput` |
| `four` | [quartic_survival, higher_powers](Orbit/PowerSpeeds.lean) | `Rational.PInput` and `Twelve.OInput` |

The shifts in Theorem 1 may vary with the speed and the index.
`growing_width` checks why the boundedness of $`\mu`$ matters even for a
singleton. Theorem 2 also gives the strict bound

```math
P(x)>x^2\left(\frac1{4000000}-\frac{x-1}{2}\right)
\qquad(1\le x\le 2).
```

Theorems 3 and 4 give $`\mathrm{ML}>13/(12k)>1/k>1/(k+1)`$ at zero
phase. See [HighAlternative.lean](Orbit/HighAlternative.lean).
This proves the high alternative of the amended spectrum under the stated
conditions. The general conjecture and the full square-speed threshold
remain open here.

## Comparison inputs

The signatures `Sources.height` and `Sources.x_cover` in [Conventions.lean](Conventions.lean)
expand the two restricted inputs. They are explicit parameters where needed.
The upstream inequalities remain assumptions. These proofs establish every
subsequent bound, including the counts of directions and relations.

* [P, Theorem 2.1](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/build/main.tex#L663-L853)
  and [Lemma 2.2](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/build/main.tex#L938-L952)
  enter through [PComparison](Orbit/PComparison.lean). The mark is
  $`(1,0)`$ over the rationals, the order is constant on one interval,
  and the metric comes from a positive-determinant integral matrix
  normalized to determinant one. [WittData](Orbit/WittData.lean) and
  [FlagLattice](Orbit/FlagLattice.lean) record the ring facts and
  the two row conditions. [PivotSlots](Orbit/PivotSlots.lean) retains
  attainment at rational shifts and continuity. The kernel proves
  the contact estimate, including the case of a heavy flag line.
* [O, Sections 3 to 6](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Beals-conjecture-and-primes-of-order-three-December-14-2026/build/main.tex#L711-L2690)
  enters through [XComparison](Orbit/XComparison.lean) with
  $`A=B+C`$ positive and pairwise coprime. At orders one and two
  [FullFibre](Orbit/FullFibre.lean) uses twelve marks and the
  zero-weight chart test. The arguments and coefficients may lie in
  different fields. [CompletedCoefficients](Orbit/CompletedCoefficients.lean)
  passes through integral congruences. The proof derives the losses
  at low orders, sums over places and proves the height bound.
  No power-sum estimate is included in the interface.

## Navigating the proofs

| Paper | Selected modules in dependency order within each topic |
| --- | --- |
| Covering and transitions | [Arc](Orbit/Arc.lean), [Ownership](Orbit/Ownership.lean), [Handoff](Orbit/Handoff.lean), [PassRate](Orbit/PassRate.lean) |
| Weighted pairs | [Grid](Orbit/Grid.lean), [Median](Orbit/Median.lean), [Extraction](Orbit/Extraction.lean), [WidthIneq](Orbit/WidthIneq.lean), [Narrow](Orbit/Narrow.lean) |
| Uniform gap | [Sifting](Orbit/Sifting.lean), [WeightBound](Orbit/WeightBound.lean), [Slices](Orbit/Slices.lean), [Grid30](Orbit/Grid30.lean), [Grid232](Orbit/Grid232.lean) |
| Sparse multiples | [Deletion](Orbit/Deletion.lean), [PairInversion](Orbit/PairInversion.lean), [TileCost](Orbit/TileCost.lean), [Decorrelate](Orbit/Decorrelate.lean), [Certificates](Orbit/Certificates.lean), [Recover](Orbit/Recover.lean) |
| Two observations and relation counts | [MomentTest](Orbit/MomentTest.lean), [Selection](Orbit/Selection.lean), [BonusControl](Orbit/BonusControl.lean), [SpectralTransfer](Orbit/SpectralTransfer.lean) |
| Projective directions | [Contact](Orbit/Contact.lean), [AdaptiveOrders](Orbit/AdaptiveOrders.lean), [DirectionBound](Orbit/DirectionBound.lean) |
| Quartic height | [PairedFibres](Orbit/PairedFibres.lean), [GlobalLoss](Orbit/GlobalLoss.lean), [OrderAssembly](Orbit/OrderAssembly.lean), [QuarticTransfer](Orbit/QuarticTransfer.lean) |
| Cubic fixed coefficients | [GraphCore](Orbit/GraphCore.lean), [SeparatedProjection](Orbit/SeparatedProjection.lean), [PopularProgression](Orbit/PopularProgression.lean), [SparseRuns](Orbit/SparseRuns.lean), [CubicIndex](Orbit/CubicIndex.lean) |
| Large coefficients | [SectorSigns](Orbit/SectorSigns.lean), [SectorEnvelope](Orbit/SectorEnvelope.lean), [RepairRow](Orbit/RepairRow.lean), [FullLineBudget](Orbit/FullLineBudget.lean) |
| Summation and thresholds | [FactorTree](Orbit/FactorTree.lean), [MomentIteration](Orbit/MomentIteration.lean), [LinePacking](Orbit/LinePacking.lean), [CountTransfer](Orbit/CountTransfer.lean), [Thresholds](Orbit/Thresholds.lean) |

## Reproduce the verification

Use Lean 4.24.0 and Mathlib v4.24.0 with matching package dependencies.
Supply the library search roots in `LEAN_PATH`, separated according to
the platform. Exclude every copy of the project modules. This tree
needs no other research repository, downloaded certificates or solver.
Use either command from this directory.

```powershell
pwsh -NoProfile -ExecutionPolicy Bypass -File ./verify.ps1 -Jobs 4
powershell.exe -NoProfile -ExecutionPolicy Bypass -File ./verify.ps1
```

[verify.ps1](verify.ps1) accepts `-Lean` and `-MathlibPath` for explicit paths.
The defaults are `lean` from the command search path, three concurrent jobs
and two Lean threads per job. The script creates a fresh directory under
the sibling `work` directory, compiles 382 proof modules with
`--trust=0 -DwarningAsError=true` and runs [Check.lean](Check.lean).
It checks 2,296 named dependency lists against the proof sources.

[Kernel.lean](Kernel.lean) reads the newly compiled declarations directly
and replays them in a fresh library environment at trust level zero with
the project build removed from the search path. It checks 5,610 distinct
declarations, including the proofs among 4,258 theorem entries with
52 exact repeats. The replay rejects unexpected declaration kinds,
safety flags and name collisions. It checks the comparison dependencies
in both statement types and transitive declaration graphs. The only
foundational principles used by the collection are `propext`,
`Classical.choice` and `Quot.sound`.

Verification compares the UTF-8 output with normalized LF line endings
to [verify.log](verify.log) byte for byte and removes its temporary build.
[files.sha256](files.sha256) covers every file in this directory except
itself, including the log. Preserve the checkout bytes.
`-HashesOnly` checks only the digests. The separate `-Refresh` switch
is for maintainers regenerating the two certificates.
