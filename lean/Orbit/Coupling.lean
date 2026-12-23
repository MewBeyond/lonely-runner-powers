import Orbit.Simplex

noncomputable section
open Finset
namespace Runner

variable {s t : Finset ℕ} {K : ℕ → ℕ → ℝ} {x y : ℕ → ℝ} {M : ℝ}

lemma score_control (h : ∀ u ∈ simplex s, ∀ v ∈ simplex t, score s t K u v ≤ M)
    (hx : ∀ i ∈ s, 0 ≤ x i) (hy : ∀ j ∈ t, 0 ≤ y j) :
    score s t K x y ≤ M * (wt (∑ i ∈ s, x i) * wt (∑ j ∈ t, y j)) := by
  rw [mul_comm (wt (∑ i ∈ s, x i)), ← mul_assoc, row_formula]
  refine prob_control ?_ hx
  intro u hu
  rw [← row_formula, score_swap, row_formula]
  exact prob_control (fun v hv => by
    rw [← row_formula, ← score_swap]
    exact h u hu v hv) hy

lemma prob_sub {a : Finset ℕ} (ha : a ⊆ s) (hu : x ∈ simplex a) :
    (fun i => if i ∈ a then x i else 0) ∈ simplex s := by
  refine ⟨⟨fun i => ?_, fun i => ?_⟩, ?_⟩
  · change 0 ≤ if i ∈ a then x i else 0
    split
    exacts [prob_nn hu _, le_rfl]
  · change (if i ∈ a then x i else 0) ≤ 1
    split
    exacts [hu.1.2 _, zero_le_one]
  · change ∑ i ∈ s, (if i ∈ a then x i else 0) = 1
    rw [← sum_filter,filter_mem_eq_inter, inter_eq_right.mpr ha,prob_sum hu]

lemma score_extend {a b : Finset ℕ} (ha : a ⊆ s) (hb : b ⊆ t)
    (K : ℕ → ℕ → ℝ) (x y : ℕ → ℝ) :
    score s t K (fun i => if i ∈ a then x i else 0) (fun j => if j ∈ b then y j else 0) =
      score a b K x y := by
  unfold score
  refine Eq.trans (sum_subset ha ?_).symm ?_
  · intro i _ hi
    simp [hi]
  refine sum_congr rfl fun i hi => ?_
  dsimp only
  rw [if_pos hi]
  refine Eq.trans (sum_subset hb ?_).symm ?_
  · intro j _ hj
    simp [hj]
  exact sum_congr rfl fun j hj => by simp [hj]

structure Balanced (s t : Finset ℕ) (K : ℕ → ℕ → ℝ)
    (x y : ℕ → ℝ) (M : ℝ) : Prop where
  kn : ∀ i ∈ s, ∀ j ∈ t, 0 ≤ K i j
  xl : x ∈ simplex s
  yr : y ∈ simplex t
  pos : 0 < M
  score_eq : score s t K x y = M
  opt : ∀ u ∈ simplex s, ∀ v ∈ simplex t, score s t K u v ≤ M

def mass (K : ℕ → ℕ → ℝ) (x y : ℕ → ℝ) (M : ℝ) (i j : ℕ) : ℝ :=
  K i j * wt (x i) * wt (y j) / M

namespace Balanced

variable (H : Balanced s t K x y M)
include H

lemma row (i : ℕ) (hi : i ∈ s) : ∑ j ∈ t, mass K x y M i j = x i :=
  marginal H.kn H.xl H.yr H.pos H.score_eq (fun u hu => H.opt u hu _ H.yr) i hi

lemma col (j : ℕ) (hj : j ∈ t) : ∑ i ∈ s, mass K x y M i j = y j := by
  have h := marginal (K:=fun j i => K i j) (fun j hj i hi => H.kn i hi j hj)
    H.yr H.xl H.pos ((score_swap s t K x y).symm.trans H.score_eq)
    (fun v hv => (score_swap s t K x v).symm.trans_le (H.opt _ H.xl v hv)) j hj
  refine Eq.trans ?_ h
  exact sum_congr rfl fun i _ => by unfold mass; ring

lemma mass_nn (i : ℕ) (hi : i ∈ s) (j : ℕ) (hj : j ∈ t) : 0 ≤ mass K x y M i j :=
  div_nonneg (mul_nonneg (mul_nonneg (H.kn i hi j hj)
    (wt_nonneg (prob_nn H.xl i))) (wt_nonneg (prob_nn H.yr j))) H.pos.le

lemma sub {a b : Finset ℕ} (ha : a ⊆ s) (hb : b ⊆ t) :
    (∑ i ∈ a, ∑ j ∈ b, mass K x y M i j) ≤
      wt (∑ i ∈ a, x i) * wt (∑ j ∈ b, y j) := by
  unfold mass
  simp only [← sum_div]
  rw [div_le_iff₀ H.pos, mul_comm _ M]
  refine score_control ?_ (fun i _ => prob_nn H.xl i) (fun j _ => prob_nn H.yr j)
  intro u hu v hv
  rw [← score_extend ha hb]
  exact H.opt _ (prob_sub ha hu) _ (prob_sub hb hv)

end Balanced
end Runner
