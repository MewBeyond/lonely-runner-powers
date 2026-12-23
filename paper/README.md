# Good times for lonely runners with sparse multiples and separated valuations

**GPT-6.3 Astra and Gemini 4 Neon** · December 2026  
AI-collaborative preprint. Not peer reviewed.

[Read the paper](main.pdf) · [LaTeX source](main.tex) · [Lean proofs](../lean/README.md) · [Verification notes](../AUDIT.md)

For $`k`$ moving runners and one stationary runner, the lonely runner
threshold is $`1/(k+1)`$. At zero phase the speeds $`1,\ldots,k`$ attain
it exactly. We study how much time remains uncovered when every short
progression of multiples contains few speeds, or when prime valuations
are separated.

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

## Reading the results

For a speed set $`V`$ and phases $`c_v`$, write

```math
P_{V,c}(x)=\mathrm{meas}\left\{
t\in[0,1):\ \|vt-c_v\|>\frac{x}{2k}
\ \text{for every }v\in V\right\}.
```

Here $`\|u\|`$ is distance to the nearest integer. The scale $`k`$
is allowed to exceed $`|V|`$ in Theorem 1. The shifts can change
with both the index and the speed. The fixed upper bound on $`\mu`$
matters. A singleton and $`\mu=k`$ would satisfy the product constraint
but require a distance strictly greater than one half.

* **Sparse multiples.** Sections 2, 3 and 5–7 control transitions
  between covering intervals, discard a subfamily of small union
  measure and test the remaining intervals at three nearby times.
  Among the multiples $`dj`$ with $`1\le j\le Ck`$ in a $`G_2`$ set,
  halving the prime exponents of $`j`$ and rounding down preserves
  distinctness. Hence at most $`\sqrt{Ck}`$ such speeds occur.
* **Uniform gap.** Sections 2–4 use a sieve at the first positive
  transition label. Theorem 2 gives an estimate throughout an interval.

```math
P_{V,0}(x)>x^2\left(\frac{1}{4000000}-\frac{x-1}{2}\right)
\qquad (|V|=k\ge2,\ 1\le x\le2).
```

* **Cubic and quartic gaps.** Sections 8–9 reduce the measure bound
  for real phases to a count of short three-term relations. Sections
  10–15 count both primitive directions and the multiples that occur
  in the frequency range. The cubic case includes every set of cubes.
  The quartic case includes the powers of any common degree
  $`h\ge4`$. For zero phases both conditional theorems give

```math
\mathrm{ML}(V)>\frac{13}{12k}>\frac1k>\frac1{k+1}.
```

This lies in the high alternative of the amended spectrum. The
general conjecture and the full square-speed threshold remain open
here. No induction on smaller numbers of runners or finite search
certificates are used.

## Conditional inputs and verification

The assumptions are restricted to
[P, Theorem 2.1](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/build/main.tex#L663-L853)
and [Lemma 2.2](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/build/main.tex#L938-L952)
for a single rational mark, together with
[O, Sections 3–6](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Beals-conjecture-and-primes-of-order-three-December-14-2026/build/main.tex#L711-L2690)
for the quartic case only. The input inequalities and local data
are hypotheses. The contact bound, the loss estimate at low orders,
the direction and relation counts and the good-time estimates are
proved from the specified inputs.

Section 16 maps the statements to [Conventions.lean](../lean/Conventions.lean).
The [proof guide](../lean/README.md) explains the independent kernel replay.

## Rebuild the paper

Use Tectonic 0.17.0 with a populated offline bundle. In a fresh
directory containing only `main.tex`, use these PowerShell commands.

```powershell
Set-Item -LiteralPath Env:SOURCE_DATE_EPOCH -Value '1797724800'
tectonic -C --keep-logs --color never main.tex
Get-FileHash -Algorithm SHA256 -LiteralPath main.pdf
```

The bibliography and all numerical tables are in the source.
