import Orbit.TwelveLoss
import Orbit.LogValues

noncomputable section
open Finset
namespace Runner
namespace Twelve

def MeanRoot (A B C : ℕ) (Z : ℝ) :=
  0 < Z ∧ Z^3 = 3*Z + 2*(Real.sqrt (B/(A:ℝ)) + Real.sqrt (C/(A:ℝ)))

lemma log_three : Real.log 3 < 11/10 := by
  apply (Real.log_lt_iff_lt_exp (by norm_num)).mpr
  rw [show (11:ℝ)/10=1+↑(4:ℕ)*(1/40:ℝ) by norm_num,Real.exp_add,Real.exp_nat_mul]
  have h : 41/40 ≤ Real.exp (1/40) := by linarith only [Real.add_one_le_exp (1/40)]
  exact lt_of_lt_of_le (show (3:ℝ) < 2.7182818283*(41/40:ℝ)^4 by norm_num)
    (mul_le_mul Real.exp_one_gt_d9.le (pow_le_pow_left₀ (by norm_num) h _)
      (by norm_num) (Real.exp_pos _).le)

lemma root_bound {A B C : ℕ} (ha : 0 < A) (hab : A=B+C)
    {Z : ℝ} (hz : MeanRoot A B C Z) :
    Real.log Z/2 ≤ 37/100 := by
  obtain ⟨h₀,h⟩ := hz
  have ha' : 0 < (A:ℝ) := by exact_mod_cast ha
  let x := Real.sqrt (B/(A:ℝ))
  let y := Real.sqrt (C/(A:ℝ))
  have he : x^2+y^2=1 := by
    rw [Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),← add_div,
      ← Nat.cast_add,← hab,div_self ha'.ne']
  have hu : 2*(x+y) ≤ 283/100 := by
    nlinarith only [he,sq_nonneg (x-y)]
  have hb : Z ≤ 209/100 := by
    change Z^3 = 3*Z+2*(x+y) at h
    by_contra! e
    have hl : 4 ≤ Z^2 := by nlinarith
    nlinarith only [h,hu,e,mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr e.le)]
  have ht := Real.log_le_sub_one_of_pos (div_pos h₀ (by norm_num : (0:ℝ)<2))
  rw [Real.log_div h₀.ne' (by norm_num)] at ht
  linarith only [hb,ht,logTwoHi]

lemma arch_combined {A B C : ℕ} (ha : 0 < A) (hab : A=B+C)
    {Z : ℝ} (hz : MeanRoot A B C Z) :
    Real.log Z/2 + Real.log 3/4 - 31891/100000 +
      (2/3*Real.log 2+23/36*Real.log 3) ≤ 7187/300000*(90*Real.log 2) := by
  linarith only [root_bound ha hab hz,log_three,logTwoLo]

end Twelve
end Runner
