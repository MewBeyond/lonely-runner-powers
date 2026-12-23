import Orbit.ThickDecomposition
import Orbit.PowerSeriesBound

noncomputable section
open Finset
namespace Runner
namespace Directions

def box₄ (M : ℕ) : Finset Quad := Icc 1 M ×ˢ Icc 1 M ×ˢ Icc 1 M ×ˢ Icc 1 M
def toll (n : ℕ) := (n:ℝ)^(-(5/4):ℝ)
def fee (x : Quad) := (x.1:ℝ)⁻¹ * (toll x.2.1 * (toll x.2.2.1 * toll x.2.2.2))
def weight (h n : ℕ) := (n:ℝ)^(-1/(h:ℝ))

lemma toll_nn (n : ℕ) : 0 ≤ toll n := Real.rpow_nonneg (by positivity) _
lemma fee_nn (x : Quad) : 0 ≤ fee x :=
  mul_nonneg (by positivity) (mul_nonneg (toll_nn _) (mul_nonneg (toll_nn _) (toll_nn _)))

lemma fee_box (M : ℕ) : ∑ x ∈ box₄ M, fee x ≤ (1+Real.log M)*125 := by
  have hh : (∑ i ∈ Icc 1 M, (i:ℝ)⁻¹) ≤ 1+Real.log M := by
    simpa [harmonic_eq_sum_Icc,one_div] using harmonic_le_one_add_log M
  have h₀ : 0 ≤ ∑ i ∈ Icc 1 M, toll i := sum_nonneg fun i _ => toll_nn i
  have h₁ : (∑ i ∈ Icc 1 M, toll i) ≤ 5 := fifth_sum M
  simp only [box₄,sum_product,fee,← mul_sum,← sum_mul]
  have h₂ := mul_le_mul h₁ h₁ h₀ (by norm_num)
  have h₃ := mul_le_mul h₁ h₂ (mul_nonneg h₀ h₀) (by norm_num)
  exact (mul_le_mul hh h₃ (mul_nonneg h₀ (mul_nonneg h₀ h₀))
    (by linarith [Real.log_natCast_nonneg M])).trans_eq (by ring)

lemma toll_bound {h j y : ℕ} (hg : 3 ≤ h) (he : h ≤ 4) (hj : 0 < j) (hy : 0 < y) :
    ((y:ℝ)^(h+j))^(-1/(h:ℝ)) ≤ toll y := by
  rw [← Real.rpow_natCast_mul (by positivity)]
  refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hy) ?_
  rw [← mul_div_assoc,div_le_iff₀ (by exact_mod_cast (show 0 < h by omega) : 0 < (h:ℝ))]
  push_cast
  linarith only [show (h:ℝ) ≤ 4 by exact_mod_cast he,show (1:ℝ) ≤ j by exact_mod_cast hj]

lemma rebuild_fee {h : ℕ} (hg : 3 ≤ h) (he : h ≤ 4) {x : Quad}
    (ha : 0 < x.1) (hb : 0 < x.2.1) (hc : 0 < x.2.2.1) (hd : 0 < x.2.2.2) :
    weight h (rebuild h x) ≤ fee x := by
  rw [weight,rebuild,fee,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,
    Nat.cast_pow,Nat.cast_pow,Nat.cast_pow,Nat.cast_pow,
    Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_natCast_mul (by positivity),
    mul_div_cancel₀ _ (show (h:ℝ) ≠ 0 by exact_mod_cast (by omega : h ≠ 0)), Real.rpow_neg_one]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (toll_bound hg he (by decide) hb)
    (mul_le_mul (toll_bound hg he (by decide) hc) (toll_bound hg he (by decide) hd)
      (by positivity) (toll_nn _)) (by positivity) (toll_nn _)) (by positivity)

end Directions
end Runner
