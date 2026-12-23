import Orbit.Binary
import Mathlib.Analysis.Complex.ExponentialBounds

noncomputable section
open Finset
namespace Runner
lemma logTwoLo : 693/1000 < Real.log 2 := by linarith only [Real.log_two_gt_d9]
lemma logTwoHi : Real.log 2 < 694/1000 := by linarith only [Real.log_two_lt_d9]
lemma bp_small : bp (-40) < 1/10^12 := by
  rw [bp_neg,bp];norm_num

lemma bp_lower_const {t : ℝ} (h : 500000 ≤ t) : (10:ℝ)^30 < bp t := by
  refine lt_of_lt_of_le ?_ (bp_mono (show 100 ≤ t by linarith))
  norm_num [bp]
lemma bp_sqrt (t : ℝ) : Real.sqrt (bp t) = bp (t/2) := by
  rw [Real.sqrt_eq_rpow,bp_rpow];congr 1;ring
lemma bp_multiply {x y a b : ℝ} (hx : 0 ≤ x) (hxa : x ≤ bp a) (hy : y ≤ bp b) :
    x*y ≤ bp (a+b) := by
  rw [bp_add]
  exact (mul_le_mul_of_nonneg_left hy hx).trans (mul_le_mul_of_nonneg_right hxa (bp_nn _))

lemma bp_scale {x y a b : ℝ} (hx : x ≤ bp a) (hy : bp b ≤ y) :
    x/y ≤ bp (a-b) := by
  rw [bp_sub]
  exact div_le_div₀ (bp_nn _) hx (bp_pos _) hy

end Runner
