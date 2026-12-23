import Orbit.FactorialMeans

noncomputable section
open Finset
namespace Runner
namespace Trio.World
variable (A : World)
def rate := 2*level/A.k
def cost (u : ℝ) := 24*u*A.rate*(5/bp (A.t/3))
def spread := 2*(A.B:ℝ)^3*A.L
def fringe := bp (2*A.t/3)*A.rate^2

lemma rate_pos : 0 < A.rate := div_pos (mul_pos (by norm_num) level_pos) A.kpos
lemma spread_pos : 0 < A.spread := by unfold spread; have := A.B_pos; have := A.L_pos; positivity
lemma cost_pos {u : ℝ} (h : 0 < u) : 0 < A.cost u := by
  have := A.rate_pos
  have := bp_pos (A.t/3)
  unfold cost; positivity

lemma budget_cost {u : ℝ} (hu : u ≤ bp (4*A.t/15+2)) :
    A.k * A.cost u ≤ dust/2 := by
  rw [cost,rate,show (A.k:ℝ)*(24*u*(2*level/A.k)*(5/bp (A.t/3))) =
    (240*level*u)/bp (A.t/3) from by have := A.kpos;field_simp;ring]
  have g : 240*level*u ≤ bp 10 * bp (4*A.t/15+2) :=
    (mul_le_mul_of_nonneg_left hu (by norm_num [level] : 0 ≤ 240*level)).trans
      (mul_le_mul_of_nonneg_right (by norm_num [bp,level]) (bp_nn _))
  refine (div_le_div_of_nonneg_right g (bp_nn _)).trans ?_
  rw [← bp_add,← bp_sub]
  refine (bp_mono (b:=-30) ?_).trans ?_
  · linarith only [A.tb]
  rw [bp_neg]
  norm_num [bp,dust]

lemma spread_cost : A.k * A.cost A.spread ≤ dust/2 := by
  apply A.budget_cost
  unfold spread
  have h := mul_le_mul
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ A.B_pos.le A.Bcap 3) (by norm_num : (0:ℝ) ≤ 2))
    A.Lb A.L_pos.le (mul_nonneg (by norm_num) (pow_nonneg (bp_nn _) _))
  refine h.trans ?_
  rw [← bp_one,bp_pow,← bp_add,← bp_add,bp_le,bp_one]
  push_cast
  linarith only [A.tb,A.tκ]

lemma fringe_cost : A.k * A.fringe ≤ dust/2 := by
  rw [fringe,rate,show (A.k:ℝ)*(bp (2*A.t/3)*(2*level/A.k)^2) =
    (2*level)^2*bp (2*A.t/3)/A.k from by have := A.kpos;field_simp]
  rw [A.kbp]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (show (2*level)^2 ≤ bp 5 by norm_num [bp,level]) (bp_nn _)) (bp_nn _)).trans ?_
  rw [← bp_add,← bp_sub]
  refine (bp_mono (b:=-30) ?_).trans ?_
  · linarith only [A.tb]
  rw [bp_neg]
  norm_num [bp,dust]

lemma loss_cost : A.k*(bp (A.t/15)*A.cost (4*A.R^2)) ≤ dust := by
  have h : bp (A.t/15)*(4*A.R^2) ≤ bp (4*A.t/15+2) := by
    rw [A.Rbp,show (4:ℝ) = bp 2 by norm_num [bp],bp_pow,← bp_add,← bp_add,bp_le,show bp 2 = 4 by norm_num [bp]]
    push_cast
    linarith
  have he : bp (A.t/15)*A.cost (4*A.R^2) = A.cost (bp (A.t/15)*(4*A.R^2)) := by
    unfold cost;ring
  rw [he]
  exact (A.budget_cost h).trans (half_le_self dust_pos.le)

end Trio.World
end Runner
