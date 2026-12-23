import Orbit.PComparison
import Orbit.XComparison
import Orbit.Thresholds
import Orbit.FullLineBudget
import Orbit.QuarticTransfer
import Orbit.CountTransfer

/-! The only hypothesis interfaces for the two power results are PInput
and OInput. In particular no statement about a smaller speed set
is passed to either theorem. -/

noncomputable section
open Finset
namespace Runner
variable {k h : ℕ} {S : Finset ℕ}

/-- The cubic gap bound for all real phases under the rational comparison input. -/
theorem cubic_survival (hp : Rational.PInput) (ht : cubicThreshold ≤ k)
    (hn : S.card = k) (hs : PosSet S) (H : ValGap 3 S) (c : ℕ → ℝ) :
    1/1000 < survival k S c (13/6) := by
  have hk := cubic_bits ht
  rw [← hn] at hk
  exact Trio.count_transfer₃ hs hn H (many_cubic ht)
    (Trio.cubic_output hp.specialize hs H hk) (Sectors.large_three hp.specialize H hs) c

/-- The quartic gap bound for all real phases with the additional twelve-point input. -/
theorem quartic_survival (hp : Rational.PInput) (ho : Twelve.OInput) (ht : quarticThreshold ≤ k)
    (hn : S.card = k) (hs : PosSet S) (H : ValGap 4 S) (c : ℕ → ℝ) :
    1/1000 < survival k S c (13/6) :=
  Trio.count_transfer₄ hs hn H (quartic_bits ht)
    (Trio.quartic_arithmetic ho.specialize hs H) (Sectors.large_four hp.specialize H hs) c

theorem cubes (hp : Rational.PInput) (ht : cubicThreshold ≤ k)
    (hn : S.card = k) (hs : PosSet S) (H : Powers 3 S) (c : ℕ → ℝ) :
    1/1000 < survival k S c (13/6) :=
  cubic_survival hp ht hn hs H.gap c

theorem higher_powers (hp : Rational.PInput) (ho : Twelve.OInput) (ht : quarticThreshold ≤ k)
    (hn : S.card = k) (hs : PosSet S) (hh : 4 ≤ h) (H : Powers h S) (c : ℕ → ℝ) :
    1/1000 < survival k S c (13/6) :=
  quartic_survival hp ho ht hn hs (H.gap.weaken hh) c

end Runner
