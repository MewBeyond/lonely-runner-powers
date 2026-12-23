import Orbit.VolumeTransfer

noncomputable section
open Finset
namespace Runner
namespace Trio
open Slot Twelve

variable {u t e : Cell} {g U : ℕ}

lemma term_height (hu : Positive u) (he : Positive e) (ht : Positive t)
    (hg : 0<g) (hs : scale₃ g t = coeffTimes u e) (i : Slot) :
    Real.log ↑(at₃ u i) + Real.log ↑(at₃ e i) ≤ Real.log g + Real.log (top₃ t) := by
  have h : 0 < top₃ t := (ht i).trans_le (coord_top t i)
  have heq : at₃ u i * at₃ e i ≤ g*top₃ t := by
    rw [← coeff_coord,← hs,at_scale]
    exact Nat.mul_le_mul_left _ (coord_top ..)
  have hh := Real.log_le_log (Nat.cast_pos (α:=ℝ) |>.mpr (Nat.mul_pos (hu i) (he i)))
    (Nat.cast_le.mpr heq)
  rw [Nat.cast_mul,Nat.cast_mul,Real.log_mul (by exact_mod_cast (hu i).ne')
    (by exact_mod_cast (he i).ne'),Real.log_mul (by exact_mod_cast hg.ne')
      (by exact_mod_cast h.ne')] at hh
  exact hh

lemma cap_height (he : Positive e) (hc : top₃ e ≤ U) (i : Slot) :
    Real.log (volume₃ e) ≤ Real.log ↑(at₃ e i) + 2*Real.log U := by
  have hu : 0 < U := (he i).trans_le ((coord_top _ i).trans hc)
  have hh := Real.log_le_log (Nat.cast_pos.mpr (volume₃_pos he))
    (Nat.cast_le.mpr (omit_one _ i hc))
  rw [Nat.cast_mul,Nat.cast_pow,Real.log_mul (by exact_mod_cast (he i).ne')
    (by positivity),Real.log_pow] at hh
  push_cast at hh;exact hh

lemma quartic_top (hO : O) (hu : Positive u) (he : Positive e)
    (hu' : gcd₃ u=1) (hw : Wide u) (ha : Adds (coeffTimes u e)) (hc : top₃ e ≤ U) :
    (top₃ u:ℝ) < bp 90 * (U:ℝ)^46 := by
  have ht := coeff_pos hu he
  have hs := scale_lowered (coeffTimes u e)
  have hp := speed_height hO hu he ht.lower ht.gcd hs ht.reduce hu' hw (ha.reduce ht)
  obtain ⟨i,hi⟩ := top_attained u
  have hv := term_height hu he ht.lower ht.gcd hs i
  rw [hi] at hv
  have heq := (coord_top e i).trans hc
  have hn : 0 < U := (he i).trans_le heq
  apply lt_of_not_ge
  intro hb
  have hb' := Real.log_le_log (mul_pos (bp_pos _) (pow_pos (Nat.cast_pos.mpr hn) _)) hb
  rw [Real.log_mul (bp_pos _).ne' (by positivity),Real.log_pow,log_bp] at hb'
  push_cast at hb'
  linarith only [hp,hv,cap_height he hc i,Real.log_natCast_nonneg (gcd₃ (coeffTimes u e)),hb',
    Real.log_le_log (Nat.cast_pos.mpr (he i)) (Nat.cast_le.mpr heq),Real.log_natCast_nonneg U]

end Trio
end Runner
