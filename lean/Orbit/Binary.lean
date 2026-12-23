import Orbit.Base

noncomputable section
open Finset
namespace Runner

/-- Binary exponential and logarithm for keeping the large thresholds symbolic. -/
def bp (x : ℝ) : ℝ := (2:ℝ)^x
def bits (x : ℝ) := Real.log x / Real.log 2

variable {a b x y : ℝ}
lemma bp_pos (x : ℝ) : 0 < bp x := Real.rpow_pos_of_pos (by norm_num) _
lemma bp_nn (x : ℝ) : 0 ≤ bp x := (bp_pos _).le
lemma bp_strict : StrictMono bp := fun _ _ e => Real.rpow_lt_rpow_of_exponent_lt (by norm_num) e
lemma bp_mono : Monotone bp := bp_strict.monotone
lemma bp_le : bp x ≤ bp y ↔ x ≤ y := bp_strict.le_iff_le
lemma bp_lt : bp x < bp y ↔ x < y := bp_strict.lt_iff_lt

lemma bp_zero : bp 0 = 1 := Real.rpow_zero _
lemma bp_one : bp 1 = 2 := Real.rpow_one _
lemma one_le_bp (h : 0 ≤ x) : 1 ≤ bp x := bp_zero.symm.trans_le (bp_mono h)
lemma one_lt_bp (h : 0 < x) : 1 < bp x := bp_zero.symm.trans_lt (bp_strict h)

lemma bp_add (x y : ℝ) : bp (x+y) = bp x * bp y :=
  Real.rpow_add (by norm_num : (0:ℝ)<2) _ _
lemma bp_sub (x y : ℝ) : bp (x-y) = bp x / bp y :=
  Real.rpow_sub (by norm_num : (0:ℝ)<2) _ _
lemma bp_neg (x : ℝ) : bp (-x) = (bp x)⁻¹ :=
  Real.rpow_neg (by norm_num : (0:ℝ)≤2) _
lemma bp_rpow (x y : ℝ) : bp x ^ y = bp (x*y) :=
  (Real.rpow_mul (by norm_num : (0:ℝ)≤2) _ _).symm
lemma bp_pow (x : ℝ) (n : ℕ) : bp x ^ n = bp (x*n) := by
  rw [← bp_rpow,Real.rpow_natCast]
lemma bp_nat (n : ℕ) : bp n = (2:ℝ)^n := Real.rpow_natCast _ _
lemma bp_cast (n : ℕ) : ((2^n:ℕ):ℝ) = bp n := by rw [bp_nat];push_cast;rfl
lemma log_bp (x : ℝ) : Real.log (bp x) = x*Real.log 2 := Real.log_rpow (by norm_num) _
lemma logTwo_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
lemma bp_bits (h : 0 < x) : bp (bits x) = x :=
  Real.rpow_logb (by norm_num) (by norm_num) h
lemma bits_bp (x : ℝ) : bits (bp x) = x := by
  rw [bits,log_bp,mul_div_cancel_right₀ _ logTwo_pos.ne']
lemma bits_mono (h : 0 < x) (g : x ≤ y) : bits x ≤ bits y :=
  div_le_div_of_nonneg_right (Real.log_le_log h g) logTwo_pos.le
lemma bp_le_iff (h : 0 < x) : bp y ≤ x ↔ y ≤ bits x := by
  conv_rhs => rw [← bp_le,bp_bits h]
lemma le_bp_iff (h : 0 < x) : x ≤ bp y ↔ bits x ≤ y := by
  conv_rhs => rw [← bp_le,bp_bits h]
lemma bits_cast (n : ℕ) : bits ((2^n:ℕ):ℝ) = n := by rw [bp_cast,bits_bp]
lemma log_bits (x : ℝ) : Real.log x = bits x * Real.log 2 := by
  rw [bits,div_mul_cancel₀ _ logTwo_pos.ne']

end Runner
