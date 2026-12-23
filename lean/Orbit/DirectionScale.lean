import Orbit.UniqueRemainder

noncomputable section
open Finset
namespace Runner
namespace Directions
open Rational

def scale (h W D : ℕ) := bp ((1+2*bits W-bits D)/h)
def cost (U : ℕ) := 1+Real.log (2*U)
def ambient (C : Chart) := Real.log (2*size C.Y)
structure Room (h W U D : ℕ) : Prop where
  hp : 0 < h
  top : h ≤ 4
  wp : 0 < W
  rangeW : W ≤ U
  dp : 0 < D
  initial : 2*D ≤ W^2

variable {C : Chart} {h W U D : ℕ} {l : Leaf C h W U}

lemma cost_ge (hu : 0 < U) : 1 ≤ cost U := by
  have h : (1:ℝ) ≤ U := by exact_mod_cast hu
  exact le_add_of_nonneg_right (Real.log_nonneg (by linarith))

lemma ambient_pos (C : Chart) : 0 < size C.Y :=
  size_pos fun e => by have hh := C.right;simp [e,pair] at hh

lemma ambient_nn (C : Chart) : 0 ≤ ambient C := by
  have h : (1:ℝ) ≤ size C.Y := by exact_mod_cast ambient_pos C
  exact Real.log_nonneg (by linarith)

lemma frame_height (C : Chart) (hd : 0 < D) :
    (C.frame hd).height mark ≤ ambient C := by
  apply Real.log_le_log (Frame.mark_pos _)
  rw [Frame.len,Frame.on_mark]
  have hv : eucl C.axis ^2 ≤ 2*(size C.Y:ℝ)^2 := by
    refine (eucl_two _).trans_eq ?_
    simp only [Chart.axis,size,Int.natAbs_neg,max_comm]
  have h : (1:ℝ) ≤ D := by exact_mod_cast hd
  apply le_trans (b:=eucl C.axis)
  · apply div_le_self (eucl_nn _)
    exact Real.one_le_sqrt.mpr h
  apply le_of_sq_le_sq _ (by positivity)
  nlinarith only [hv,sq_nonneg (size C.Y:ℝ)]

lemma scale_pos (h W D : ℕ) : 0 < scale h W D := bp_pos _

namespace Room
variable (b : Room h W U D)
include b

lemma up : 0 < U := b.wp.trans_le b.rangeW

lemma exact_scale : scale h W D ^h * D = 2*(W:ℝ)^2 := by
  have hh : (0:ℝ) < h := by exact_mod_cast b.hp
  have hd : (0:ℝ) < D := by exact_mod_cast b.dp
  have hw : (0:ℝ) < W := by exact_mod_cast b.wp
  rw [scale,bp_pow,div_mul_cancel₀ _ hh.ne',bp_sub,bp_bits hd,div_mul_cancel₀ _ hd.ne',
      bp_add,bp_one,mul_comm 2 (bits _),show (2:ℝ) = ↑(2:ℕ) from rfl,
      ← bp_pow,bp_bits hw]

lemma scale_ge : 1 ≤ scale h W D := by
  by_contra! e
  have g : scale h W D ^ h ≤ 1 := pow_le_one₀ (scale_pos ..).le e.le
  have d : 2*(D:ℝ) ≤ W^2 := by exact_mod_cast b.initial
  have h1 := mul_le_mul_of_nonneg_right g (Nat.cast_nonneg (α:=ℝ) D)
  rw [b.exact_scale] at h1
  linarith only [h1,d,(show (0:ℝ) < D by exact_mod_cast b.dp)]

lemma scale_cap : scale h W D ≤ 2*(U:ℝ)^2 := by
  have h1 : 1 ≤ (D:ℝ) := by exact_mod_cast b.dp
  apply le_trans (le_self_pow₀ b.scale_ge b.hp.ne')
  refine (le_mul_of_one_le_right (by have := b.scale_ge;positivity) h1).trans ?_
  rw [b.exact_scale]
  gcongr
  exact b.rangeW

lemma span : 2 ≤ 2*scale h W D := by linarith only [b.scale_ge]

lemma log_scale : Real.log (2*scale h W D) ≤ 2*cost U := by
  have h := scale_pos h W D
  refine (Real.log_le_log (y:=(2*(U:ℝ))^2) (by positivity)
    (by linarith only [b.scale_cap])).trans ?_
  rw [Real.log_pow,cost]
  push_cast
  linarith

end Room
end Directions
end Runner
