import Orbit.SectorEuler

noncomputable section
open Finset
namespace Runner
namespace Sectors

variable {x y : ℝ}

lemma cubic_envelope (hx : (2:ℝ)^36 ≤ x) (hy : y ≤ 3*x+1) (hp : 0 ≤ y) :
    Real.exp (y^(2/3:ℝ)/(2/3)) ≤ bp (x/900) := by
  have h₀ : 0 ≤ x := by linarith
  have h : y ≤ 30001/10000*x := by linarith
  rw [← Real.log_le_log_iff (Real.exp_pos _) (bp_pos _),Real.log_exp,log_bp]
  apply le_trans _ (mul_le_mul_of_nonneg_left logTwoLo.le (show 0 ≤ x/900 by positivity))
  rw [div_le_iff₀ (by norm_num : (0:ℝ)<2/3)]
  apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by positivity)
  rw [← Real.rpow_mul_natCast hp,show (2/3:ℝ)*↑(3:ℕ)=2 by norm_num,Real.rpow_two]
  refine le_trans (pow_le_pow_left₀ hp h 2) ?_
  linarith only [mul_le_mul_of_nonneg_left hx (sq_nonneg x),sq_nonneg x]

lemma quartic_envelope (hx : 14400 ≤ x) (hy : y ≤ 3*x+1) (hp : 0 ≤ y) :
    Real.exp (y^(1/2:ℝ)/(1/2)) ≤ bp (x/24) := by
  have h₀ : 0 ≤ x := by linarith
  rw [← Real.log_le_log_iff (Real.exp_pos _) (bp_pos _),Real.log_exp,log_bp]
  apply le_trans _ (mul_le_mul_of_nonneg_left logTwoLo.le (show 0 ≤ x/24 by positivity))
  rw [div_le_iff₀ (by norm_num : (0:ℝ)<1/2)]
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity)
  rw [← Real.rpow_mul_natCast hp,show (1/2:ℝ)*↑(2:ℕ)=1 by norm_num,Real.rpow_one]
  linarith only [mul_le_mul_of_nonneg_left hx h₀,hx,hy]

end Sectors
end Runner
