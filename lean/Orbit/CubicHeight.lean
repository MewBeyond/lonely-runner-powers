import Orbit.FiberHeight
import Orbit.LogValues

noncomputable section
open Finset
namespace Runner
namespace Trio

variable {S : Finset ℕ} {x t : ℝ}

lemma tangent_bits (hx : 0 < x) (a : ℝ) :
    (bits x-a)*Real.log 2 ≤ x/bp a-1 := by
  have e := Real.log_le_sub_one_of_pos (div_pos hx (bp_pos a))
  rwa [Real.log_div hx.ne' (bp_pos a).ne',log_bp,log_bits x,← sub_mul] at e

lemma log_linear (hx : 524288 ≤ x) : x ≤ bp (x/12288) := by
  have hp : 0 < x := by linarith
  have he := tangent_bits hp 19
  rw [show bp 19 = 524288 by norm_num [bp]] at he
  rw [le_bp_iff hp]
  apply le_of_mul_le_mul_right _ logTwo_pos
  nlinarith only [he,logTwoHi,logTwoLo,hx,
    mul_le_mul_of_nonneg_left logTwoLo.le hp.le]

lemma floor_log (hx : 524288 ≤ x) :
    1+Real.log (⌊bp (x/3)⌋₊:ℝ) ≤ bp (x/12288) := by
  have hp := one_le_bp (show 0 ≤ x/3 by linarith)
  have hg := Nat.floor_pos.mpr hp
  have he := Real.log_le_log (Nat.cast_pos.mpr hg) (Nat.floor_le (bp_nn _))
  rw [log_bp] at he
  refine le_trans ?_ (log_linear hx)
  linarith only [he,hx,mul_le_mul_of_nonneg_left logTwoHi.le (show 0≤x by linarith)]

lemma height_unit (hx : 524288 ≤ x) :
    (⌊bp (x/3)⌋₊:ℝ)^2 * (1+Real.log (⌊bp (x/3)⌋₊:ℝ))^((2^8:ℕ)-1)
      ≤ bp (11*x/16) := by
  refine (bp_multiply (sq_nonneg _)
    ((pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (bp_nn (x/3))) 2).trans_eq (bp_pow ..))
    ((pow_le_pow_left₀ (zero_le_one.trans (log_width _)) (floor_log hx) ((2^8:ℕ)-1)).trans_eq
      (bp_pow ..))).trans ?_
  apply bp_mono
  norm_num
  linarith

lemma count_three (hs : PosSet S) (H : ValGap 3 S) (ht : (S.card:ℝ) = bp t)
    (hx : 524288 ≤ x) :
    ((shortSet S (bp x)).card:ℝ) ≤ bp ((1+1/256)*t+11*x/16) := by
  have e : bp x ≤ bp (x/3)^3 := by rw [bp_pow,bp_le];push_cast;linarith
  refine (Nat.cast_le.mpr (section_bound hs H (by decide) (bp_nn _) e)).trans ?_
  apply le_of_pow_le_pow_left₀ (by decide : (2^8:ℕ) ≠ 0) (bp_nn _)
  have hh := fiber_count (encoded_pos S) 8 ⌊bp (x/3)⌋₊
  rw [card_image_of_injOn (code_inj hs),ht] at hh
  refine hh.trans ?_
  have hu := pow_le_pow_left₀ (mul_nonneg (sq_nonneg _)
      (pow_nonneg (zero_le_one.trans (log_width _)) _)) (height_unit hx) (2^8)
  refine (mul_le_mul_of_nonneg_left hu (pow_nonneg (bp_nn t) (2^8+1))).trans ?_
  rw [bp_pow,bp_pow,bp_pow,← bp_add,bp_le]
  norm_num
  exact le_of_eq (by ring)

lemma count_four_bp (hs : PosSet S) (H : ValGap 4 S) (ht : (S.card:ℝ) = bp t)
    (x : ℝ) : ((shortSet S (bp x)).card:ℝ) ≤ bp (t+3*x/4) := by
  refine (count_four hs H (bp_nn x)).trans_eq ?_
  rw [ht,bp_rpow,← bp_add]
  congr 1
  ring

end Trio
end Runner
