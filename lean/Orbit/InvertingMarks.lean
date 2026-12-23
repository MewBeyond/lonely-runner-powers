import Orbit.CompletedStem

noncomputable section
open Finset
namespace Runner
namespace Twelve
variable {p : ℕ} {A : Cover p} {t : A.K}

/-- Inversion changes the sign in the cubic equation. It leaves
the mark in projective coordinates and its two charts unchanged. -/
def Mark.inverted (M : Mark A t) (ht : t ≠ 0) : Mark A t⁻¹ where
  u := M.u
  unz := M.unz
  flag₁ := M.flag₁
  flag₂ := M.flag₂
  rule := by
    rcases M.rule with h|h
    · right
      apply mul_right_cancel₀ ht
      rw [mul_assoc,neg_mul,mul_assoc,sub_mul,one_mul,inv_mul_cancel₀ ht,
        add_mul,one_mul,inv_mul_cancel₀ ht]
      linear_combination -h
    · left
      apply mul_right_cancel₀ ht
      rw [mul_assoc,mul_assoc,sub_mul,one_mul,inv_mul_cancel₀ ht,
        add_mul,one_mul,inv_mul_cancel₀ ht]
      linear_combination -h

lemma adjacent (A : Cover p) (t : A.K) :
    A.i*(A.i*t)⁻¹ = t⁻¹ := by
  rw [mul_inv,← mul_assoc,mul_inv_cancel₀ A.i_nz,one_mul]

lemma reverseRatio {b c : ℕ} (ht : t^4 = -(b:A.K)/(c:A.K)) :
    ((A.i*t)⁻¹)^4 = -(c:A.K)/(b:A.K) := by
  rw [inv_pow,mul_pow,show A.i^4 = 1 by rw [show 4=2*2 by rfl,pow_mul,A.i_sq];norm_num,
    one_mul,ht,inv_div,div_neg,neg_div]

end Twelve
end Runner
