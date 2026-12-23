import Orbit.CenterChoices

noncomputable section
open Finset
namespace Runner
namespace Sectors

def mainFee (h j : ℕ) := bp ((1+3*j-discount h j)/h + extra h j)
def oneFee (h j : ℕ) : ℝ := 2^28*(j+2)^3*mainFee h j
def allFees (h j : ℕ) : ℝ := 2^29*(j+2)^4*mainFee h j

lemma combine_box {i h j : ℕ} (hi : i ≤ j) :
    2^26*(j+2)^2*bp (2*i/h)*columns h j (reducedPrice h i j) ≤ oneFee h j := by
  have hs : 2*i/(h:ℝ)+(reducedPrice h i j/h+extra h j) ≤
      (1+3*j-discount h j)/h+extra h j := by
    rw [← add_assoc,← add_div]
    apply add_le_add_right
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    rw [reducedPrice]
    linarith only [Nat.cast_le (α:=ℝ) |>.mpr hi]
  rw [columns,mul_mul_mul_comm,← bp_add]
  have he := bp_mono hs
  refine (mul_le_mul_of_nonneg_left he (by positivity)).trans ?_
  unfold oneFee mainFee
  refine mul_le_mul_of_nonneg_right ?_ (bp_nn _)
  linarith only [show (0:ℝ) ≤ ((j:ℝ)+2)^3 by positivity]

lemma combined_fee (h j : ℕ) :
    columns h j (1+3*j-discount h j) + (↑(j+1:ℕ):ℝ)*oneFee h j ≤ allFees h j := by
  rw [allFees,oneFee,columns,Nat.cast_succ]
  change 3*((j:ℝ)+2)*mainFee h j + _ ≤ _
  rw [← mul_assoc,← add_mul]
  apply mul_le_mul_of_nonneg_right _ (bp_nn _)
  have h0 := Nat.cast_nonneg (α:=ℝ) j
  linarith only [h0,sq_nonneg (j:ℝ),pow_nonneg h0 3,pow_nonneg h0 4]

end Sectors
end Runner
