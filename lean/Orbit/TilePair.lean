import Orbit.Joint
import Orbit.RatioTail

noncomputable section
open Finset
namespace Runner

/-- All placement data except the shift between observation times. -/
structure Placement (k M : ℝ) (v w : ℕ) (I J : Tile) : Prop where
  hv : 0 < v
  hw : 0 < w
  hm : 1 ≤ M
  hk : 32*M ≤ k
  left : I.fits k M v
  right : J.fits k M w

def spanCost (k M : ℝ) (v w : ℕ) := M*(high v w:ℝ)/k

namespace Placement
variable {k M s W x y : ℝ} {v w : ℕ} {I J : Tile} (H : Placement k M v w I J)
include H

lemma swap : Placement k M w v J I := ⟨H.hw,H.hv,H.hm,H.hk,H.right,H.left⟩
lemma mpos : 0 < M := zero_lt_one.trans_le H.hm
lemma kpos : 0 < k := (mul_pos (by norm_num) H.mpos).trans_le H.hk
lemma qpos : (0:ℝ) < pitch v w := by exact_mod_cast pitch_pos H.hv H.hw
lemma gpos : (0:ℝ) < v.gcd w := by exact_mod_cast Nat.gcd_pos_of_pos_left w H.hv

lemma span_pos : 0 < spanCost k M v w := by
  have := H.mpos
  have := H.kpos
  have := high_pos H.hv w
  unfold spanCost;positivity

lemma span_cap : spanCost k M v w ≤ pitch v w/32 := by
  have he : high v w ≤ pitch v w := by
    refine max_le ?_ ?_
    · rw [pitch_swap,pitch];exact Nat.le_mul_of_pos_left _ H.hw
    rw [pitch];exact Nat.le_mul_of_pos_left _ H.hv
  have h1 : (high v w:ℝ) ≤ pitch v w := by exact_mod_cast he
  have hm := H.mpos
  rw [spanCost,div_le_iff₀ H.kpos]
  linarith only [mul_le_mul_of_nonneg_left h1 hm.le,
    mul_le_mul_of_nonneg_right H.hk H.qpos.le]

lemma one_side (hx : I.l ≤ x ∧ x ≤ I.r) :
    (pitch v w:ℝ) * |x| ≤ spanCost k M v w/2 := by
  have hv := H.hv
  have hk := H.kpos
  have hm := H.mpos
  have h : (red w v:ℝ) ≤ high v w := Nat.cast_le.mpr (le_max_right ..)
  refine le_trans (mul_le_mul_of_nonneg_left (H.left.either hx) H.qpos.le) ?_
  rw [pitch,Nat.cast_mul,spanCost]
  field_simp
  exact h

lemma both (hx : I.l ≤ x ∧ x ≤ I.r) (hy : J.l ≤ y ∧ y ≤ J.r) :
    |(pitch v w:ℝ) * (x+s-y)| ≤ spanCost k M v w + |s| * pitch v w := by
  have h1 := H.one_side hx
  have h2 := H.swap.one_side hy
  rw [pitch_swap,show spanCost k M w v = spanCost k M v w by
    simp only [spanCost,high,max_comm (red w v)]] at h2
  rw [abs_mul,abs_of_pos H.qpos]
  apply le_trans (mul_le_mul_of_nonneg_left (abs_sub ..) H.qpos.le)
  linarith only [h1,h2,mul_le_mul_of_nonneg_left (abs_add_le x s) H.qpos.le]

lemma height_length : spanCost k M v w * ((v.gcd w:ℝ)*min I.len J.len) ≤ M^2/k^2 := by
  have hk := H.kpos
  have hm := H.mpos
  unfold spanCost high
  rw [Nat.cast_max]
  rcases le_total (red w v:ℝ) (red v w) with e|e
  · rw [max_eq_left e]
    apply le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ((min_le_left ..).trans H.left.len_le) H.gpos.le) (by positivity))
    have hv := H.hv
    field_simp
    exact_mod_cast (red_mul v w).le
  rw [max_eq_right e]
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left ((min_le_right ..).trans H.right.len_le) H.gpos.le) (by positivity))
  have hw := H.hw
  field_simp
  exact_mod_cast (red_mul' v w).le

lemma product_length :
    (pitch v w:ℝ) * ((v.gcd w:ℝ)*I.len*J.len) ≤ M^2/k^2 := by
  have hk := H.kpos
  have hm := H.mpos
  have hv := H.hv
  have hw := H.hw
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul
    (mul_le_mul_of_nonneg_left H.left.len_le H.gpos.le) H.right.len_le J.len_nn
    (by positivity)) H.qpos.le)
  field_simp
  exact_mod_cast (product_pitch v w).ge
end Placement
end Runner
