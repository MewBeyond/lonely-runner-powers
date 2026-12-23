import Orbit.Grid

noncomputable section
open Finset
namespace Runner

/-- The gap on crossing a cut factors into one leading step and two distances. -/
def Separated (a b : Finset ℕ) : Prop :=
  ∃ f g : ℕ → ℕ, Set.InjOn f ↑a ∧ Set.InjOn g ↑b ∧
    ∀ i ∈ a, ∀ j ∈ b, vgap i j = 1 + f i + g j

lemma Separated.swap {a b : Finset ℕ} (hab : Separated a b) : Separated b a := by
  obtain ⟨f,g,hf,hg,h⟩ := hab
  refine ⟨g,f,hg,hf,fun i hi j hj => ?_⟩
  rw [vgap_comm,h j hj i hi]
  omega

lemma split_at (I : Finset ℕ) (m : ℕ) :
    Separated (I.filter (· < m)) (I.filter fun i => ¬ i < m) := by
  refine ⟨fun i => m-i-1,fun j => j-m,?_,?_,?_⟩
  · intro x hx y hy
    simp only [mem_coe,mem_filter] at hx hy
    dsimp only
    omega
  · intro x hx y hy
    simp only [mem_coe,mem_filter] at hx hy
    dsimp only
    omega
  intro i hi j hj
  dsimp only [vgap]
  simp only [mem_filter] at hi hj
  omega

variable {I : Finset ℕ} {x y : ℕ → ℝ} {m : ℕ → ℕ → ℝ} {B r : ℝ}

def Fine (I : Finset ℕ) (m : ℕ → ℕ → ℝ) (x y : ℕ → ℝ) (B r : ℝ) :=
  ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
    m i j ≤ B * r ^ vgap i j * wt (x i) * wt (y j)

lemma Fine.swap (H : Fine I m x y B r) : Fine I (fun j i => m i j) y x B r := by
  intro i hi j hj h
  rw [vgap_comm, mul_right_comm]
  exact H j hj i hi h.symm

lemma Grid.side_cut (H : Grid I m x y) (h : Fine I m x y B r)
    (hb : 0 ≤ B) (hr : 0 ≤ r) (hr' : r < 1)
    (P : ℕ → Prop) [DecidablePred P]
    (hc : Separated (I.filter P) (I.filter fun i => ¬P i)) :
    let X := ∑ i ∈ I with P i, x i
    let Y := ∑ i ∈ I with P i, y i
    X ≤ wt X * wt Y + rad4 (crossing B r) * (wt X * wt (1-Y)) := by
  let a := I.filter P
  let b := I.filter fun i => ¬P i
  obtain ⟨f,g,hf,hg,he⟩ := hc
  have ha : a ⊆ I := filter_subset _ _
  have ht : b ⊆ I := filter_subset _ _
  have heq : ∑ i ∈ a, x i = box a a m + box a b m := by
    unfold box
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i hi => (H.row i (ha hi)).symm.trans
      (sum_filter_add_sum_filter_not I P _).symm
  change (∑ i ∈ a, x i) ≤ _
  have h' : 1 - (∑ i ∈ a, y i) = ∑ i ∈ b, y i :=
    sub_eq_of_eq_add' (H.ys.symm.trans (sum_filter_add_sum_filter_not I P _).symm)
  refine heq.trans_le (add_le_add (H.sub a ha a ha) ?_)
  rw [h']
  refine le_trans ?_ (cross_bound hb hr hr' (x:=x) (y:=y) (fun i hi => H.xn i (ha hi))
    (fun j hj => H.yn j (ht hj)) hf hg he)
  exact sum_le_sum fun i hi => sum_le_sum fun j hj =>
    h i (ha hi) j (ht hj) (fun eq => (mem_filter.mp hj).2 (eq ▸ (mem_filter.mp hi).2))

lemma Grid.one_side (H : Grid I m x y) (h : Fine I m x y B r)
    (hb : 0 ≤ B) (hr : 0 ≤ r) (hr' : r < 1)
    (P : ℕ → Prop) [DecidablePred P]
    (hc : Separated (I.filter P) (I.filter fun i => ¬P i))
    (hw : ∑ i ∈ I with P i, (x i + y i) ≤ 1)
    (hxy : ∑ i ∈ I with P i, y i ≤ ∑ i ∈ I with P i, x i)
    {t : ℝ} (ht : 0 < t) (htu : t ≤ 13/100)
    (hz : crossing B r < gateF (71/100)) (hzt : crossing B r < gateF t) :
    ∃ u : ℝ, 0 ≤ u ∧ u ≤ t ∧ gateF u ≤ crossing B r ∧
      box (I.filter P) (I.filter P) m ≤ u^3 := by
  rw [sum_add_distrib] at hw
  have ha := filter_subset P I
  have hx := sum_nonneg (s:=I.filter P) (fun i hi => H.xn i (ha hi))
  have hy := sum_nonneg (s:=I.filter P) (fun i hi => H.yn i (ha hi))
  obtain ⟨a,b⟩ := tail_scalar hx hy hw hxy (crossing_nn B r) hz
    (H.side_cut h hb hr hr' P hc) ht htu hzt
  refine ⟨_,sq_nonneg _,a,b,(H.sub _ ha _ ha).trans ?_⟩
  refine (mul_le_mul_of_nonneg_left (wt_mono hy hxy) (wt_nonneg hx)).trans_eq ?_
  rw [wt_root hx]
  unfold rad4
  ring

end Runner
