import Orbit.Base

noncomputable section
open Finset
namespace Runner

/-- Probability vectors on a finite list, extended into the unit cube. -/
def simplex (s : Finset ℕ) : Set (ℕ → ℝ) :=
  Set.Icc 0 1 ∩ {x | ∑ i ∈ s, x i = 1}

variable {s t : Finset ℕ} {x y : ℕ → ℝ}

lemma prob_nn (h : x ∈ simplex s) (i : ℕ) : 0 ≤ x i := h.1.1 i
lemma prob_sum (h : x ∈ simplex s) : ∑ i ∈ s, x i = 1 := h.2

lemma simplex_compact (s : Finset ℕ) : IsCompact (simplex s) := by
  exact isCompact_Icc.inter_right (isClosed_eq (by fun_prop) continuous_const)

lemma prob_uniform (hs : s.Nonempty) : (fun _ => (s.card:ℝ)⁻¹) ∈ simplex s := by
  have h : (1:ℝ) ≤ s.card := by exact_mod_cast card_pos.mpr hs
  refine ⟨⟨fun _ => inv_nonneg.mpr (by linarith), fun _ => inv_le_one_of_one_le₀ h⟩, ?_⟩
  change ∑ _i ∈ s, (s.card:ℝ)⁻¹ = 1
  rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀ (by linarith)]

lemma prob_nonempty (h : x ∈ simplex s) : s.Nonempty := by
  by_contra! b
  have a := prob_sum h
  simp [not_nonempty_iff_eq_empty.mp b] at a

lemma prob_scaled (hx : ∀ i ∈ s, 0 ≤ x i) (ht : 0 < ∑ i ∈ s, x i) :
    (fun i => if i ∈ s then x i / ∑ j ∈ s, x j else 0) ∈ simplex s := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i
    change (0:ℝ) ≤ _
    dsimp only
    split
    · exact div_nonneg (hx i ‹_›) ht.le
    exact le_rfl
  · intro i
    change _ ≤ (1:ℝ)
    dsimp only
    split
    · exact (div_le_one ht).mpr (single_le_sum hx ‹_›)
    exact zero_le_one
  · change ∑ i ∈ s, (if i ∈ s then x i / ∑ j ∈ s, x j else 0) = 1
    rw [← div_self ht.ne', sum_div]
    exact sum_congr rfl fun i hi => if_pos hi

def score (s t : Finset ℕ) (K : ℕ → ℕ → ℝ) (x y : ℕ → ℝ) : ℝ :=
  ∑ i ∈ s, ∑ j ∈ t, K i j * wt (x i) * wt (y j)

lemma score_swap (s t : Finset ℕ) (K : ℕ → ℕ → ℝ) (x y : ℕ → ℝ) :
    score s t K x y = score t s (fun j i => K i j) y x := by
  unfold score
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring

lemma reach_max {A : Type*} [TopologicalSpace A] {s : Set A} {f : A → ℝ}
    (ha : IsCompact s) (hb : s.Nonempty) (hf : Continuous f) :
    ∃ z ∈ s, ∀ w ∈ s, f w ≤ f z := by
  obtain ⟨z,hz,h⟩ := ha.exists_isMaxOn hb hf.continuousOn
  exact ⟨z,hz,fun _ hw => h hw⟩

lemma reach_prod {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {s : Set A} {t : Set B} (hs : IsCompact s) (ht : IsCompact t)
    (hn : s.Nonempty) (hn' : t.Nonempty) (g : A → B → ℝ)
    (hc : Continuous (fun z : A × B => g z.1 z.2)) :
    ∃ x ∈ s, ∃ y ∈ t, ∀ x' ∈ s, ∀ y' ∈ t, g x' y' ≤ g x y := by
  obtain ⟨z,hz,h⟩ := reach_max (hs.prod ht) (hn.prod hn') hc
  exact ⟨z.1,hz.1,z.2,hz.2,fun u hu v hv => h (u,v) ⟨hu,hv⟩⟩

lemma score_max (hs : s.Nonempty) (ht : t.Nonempty) (K : ℕ → ℕ → ℝ) :
    ∃ x ∈ simplex s, ∃ y ∈ simplex t, ∀ x' ∈ simplex s, ∀ y' ∈ simplex t,
      score s t K x' y' ≤ score s t K x y := by
  refine reach_prod (simplex_compact s) (simplex_compact t) ⟨_,prob_uniform hs⟩
      ⟨_,prob_uniform ht⟩ (score s t K) ?_
  unfold score wt
  fun_prop (disch := norm_num)

lemma prob_control {f : ℕ → ℝ} {M : ℝ}
    (hf : ∀ x ∈ simplex s, (∑ i ∈ s, f i * wt (x i)) ≤ M)
    (hx : ∀ i ∈ s, 0 ≤ x i) :
    ∑ i ∈ s, f i * wt (x i) ≤ M * wt (∑ i ∈ s, x i) := by
  rcases (sum_nonneg hx).eq_or_lt with h|h
  · have h' := (sum_eq_zero_iff_of_nonneg hx).mp h.symm
    rw [← h,wt_zero,mul_zero]
    exact (sum_eq_zero fun i hi => by rw [h' i hi,wt_zero,mul_zero]).le
  have r := mul_le_mul_of_nonneg_right (hf _ (prob_scaled hx h)) (wt_pos h).le
  refine le_trans (le_of_eq ?_) r
  rw [sum_mul]
  refine sum_congr rfl fun i hi => ?_
  dsimp
  rw [if_pos hi, mul_assoc, mul_comm (wt (_ / _)), wt_scale (hx i hi) h]

/-- Equality at a maximizer determines the marginal on every row. -/
lemma prob_dual {d : ℕ → ℝ} (hx : x ∈ simplex s) (hd : ∀ i ∈ s, 0 ≤ d i)
    (he : ∑ i ∈ s, d i * wt (x i) = 1)
    (hb : ∀ u ∈ simplex s, (∑ i ∈ s, d i * wt (u i)) ≤ 1) :
    ∀ i ∈ s, d i * wt (x i) = x i := by
  have hn : ∀ i ∈ s, 0 ≤ d i ^ 4 := fun _ _ => by positivity
  have ht := prob_control (x:=fun i => d i ^ 4) hb hn
  simp only [one_mul] at ht
  have ht' : ∑ i ∈ s, d i * wt (d i ^ 4) = ∑ i ∈ s, d i ^ 4 := by
    exact sum_congr rfl fun i hi => by rw [wt_four' (hd i hi)]; ring
  rw [ht'] at ht
  have h1 := wt_small (sum_nonneg hn) ht
  let f := fun i => 3 * x i + d i^4 - 4 * (d i * wt (x i))
  have hp : ∀ i ∈ s, 0 ≤ f i := fun i hi => by
    dsimp [f]
    linarith [(wt_tangent (prob_nn hx i) (hd i hi)).1]
  have hz : ∑ i ∈ s, f i = 0 := by
    refine le_antisymm ?_ (sum_nonneg hp)
    unfold f
    rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,he,prob_sum hx]
    linarith
  intro i hi
  have h := (sum_eq_zero_iff_of_nonneg hp).mp hz i hi
  dsimp [f] at h
  rw [mul_comm]
  exact ((wt_tangent (prob_nn hx i) (hd i hi)).2 (by linarith)).1

lemma row_formula (s t : Finset ℕ) (K : ℕ → ℕ → ℝ) (x y : ℕ → ℝ) :
    score s t K x y = ∑ i ∈ s, (∑ j ∈ t, K i j * wt (y j)) * wt (x i) := by
  unfold score
  refine sum_congr rfl fun i _ => ?_
  rw [sum_mul]
  exact sum_congr rfl fun j _ => by ring

lemma marginal {K : ℕ → ℕ → ℝ} {M : ℝ}
    (hK : ∀ i ∈ s, ∀ j ∈ t, 0 ≤ K i j)
    (hx : x ∈ simplex s) (hy : y ∈ simplex t) (hM : 0 < M)
    (he : score s t K x y = M)
    (hb : ∀ u ∈ simplex s, score s t K u y ≤ M) :
    ∀ i ∈ s, ∑ j ∈ t, K i j * wt (x i) * wt (y j) / M = x i := by
  let d := fun i => (∑ j ∈ t, K i j * wt (y j)) / M
  have hd : ∀ i ∈ s, 0 ≤ d i := fun i hi =>
    div_nonneg (sum_nonneg fun j hj => mul_nonneg (hK i hi j hj)
      (wt_nonneg (prob_nn hy j))) hM.le
  have hf : ∀ z, (∑ i ∈ s, d i * wt (z i)) = score s t K z y / M := by
    intro z
    rw [row_formula, sum_div]
    exact sum_congr rfl fun i _ => div_mul_eq_mul_div _ _ _
  have hl := prob_dual hx hd (by rw [hf,he, div_self hM.ne'])
    (fun u hu => by rw [hf];exact (div_le_one hM).mpr (hb u hu))
  intro i hi
  rw [← sum_div]
  refine Eq.trans ?_ (hl i hi)
  unfold d
  rw [div_mul_eq_mul_div,sum_mul]
  congr 1
  exact sum_congr rfl fun j _ => by ring

end Runner
