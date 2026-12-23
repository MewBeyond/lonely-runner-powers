import Orbit.BoxBudget
import Orbit.CubicHeight

noncomputable section
open Finset
namespace Runner
namespace Sectors
open Trio

lemma slope_step {x : ℝ} (hx : 0 ≤ x) (a b : ℝ) (hb : 0 ≤ b)
    (he : (x+2)/bp a-1 ≤ b*(693/1000)) : bits (x+2) ≤ a+b := by
  have t : 0 < x+2 := by linarith
  have g := (tangent_bits t a).trans (he.trans (mul_le_mul_of_nonneg_left logTwoLo.le hb))
  exact (sub_le_iff_le_add'.mp (le_of_mul_le_mul_right g logTwo_pos))

lemma cubic_slope {x : ℝ} (hx : 0 ≤ x) : bits (x+2) ≤ 20+x/65536 := by
  apply slope_step hx 20 _ (by positivity)
  rw [show bp 20=1048576 by norm_num [bp]]
  linarith

lemma quartic_slope {x : ℝ} (hx : 0 ≤ x) : bits (x+2) ≤ 14+x/8192 := by
  apply slope_step hx 14 _ (by positivity)
  rw [show bp 14=16384 by norm_num [bp]]
  linarith

def margin (h : ℕ) : ℝ := if h=3 then 1/256 else 1/5

variable {h j : ℕ}

lemma budget_wide (e : Level h j) :
    31+4*bits (j+2)+((1+3*j-discount h j)/h+extra h j) ≤ (1-margin h)*j-1 := by
  have h0 := Nat.cast_nonneg (α:=ℝ) j
  rcases e with ⟨rfl,h⟩|⟨rfl,h⟩
  · have hj : (2:ℝ)^36 ≤ j := by exact_mod_cast h
    norm_num [discount,extra,margin]
    linarith only [hj,cubic_slope h0]
  have hj : (14400:ℝ) ≤ j := by exact_mod_cast h
  norm_num [discount,extra,margin]
  linarith only [hj,quartic_slope h0]

lemma fee_le (e : Level h j) :
    3*allFees h j ≤ bp ((1-margin h)*j-1) := by
  rw [allFees,mainFee]
  refine le_trans ?_ (bp_mono (budget_wide e))
  rw [bp_add (31+_),bp_add 31,show bp 31=4*2^29 by norm_num [bp]]
  have he : bp (4*bits (j+2)) = ((j:ℝ)+2)^4 := by
    rw [mul_comm,← show bp (bits (j+2))^4=bp (bits (j+2)*4) by rw [bp_pow];norm_num,
      bp_bits (by positivity)]
  rw [he]
  linarith only [show 0 ≤ ((j:ℝ)+2)^4 * bp ((1+3*j-discount h j)/h+extra h j) from
    mul_nonneg (by positivity) (bp_nn _)]

end Sectors
end Runner
