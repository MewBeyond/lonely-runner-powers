import Orbit.Base

noncomputable section
open Finset
namespace Runner
variable {ι κ : Type*} {I : Finset ι} {H K : ℝ}

lemma card_cases (P : ι → Prop) (h : ∀ J ⊆ I, (∀ x ∈ J, P x) → (J.card:ℝ) ≤ H)
    (k : ∀ J ⊆ I, (∀ x ∈ J, ¬P x) → (J.card:ℝ) ≤ K) :
    (I.card:ℝ) ≤ H+K := by
  classical
  have hh := h _ (filter_subset P I) (fun _ hx => (mem_filter.mp hx).2)
  have hk := k _ (filter_subset (fun x => ¬P x) I) (fun _ hx => (mem_filter.mp hx).2)
  have h₀ := add_le_add hh hk
  rw [← Nat.cast_add] at h₀
  refine le_trans (Nat.cast_le.mpr ?_) h₀
  apply le_trans _ (card_union_le _ _)
  exact card_le_card fun x hx => by by_cases g : P x <;> simp [hx,g]

lemma card_groups (f : ι → κ) (B : Finset κ) (cost : κ → ℝ)
    (hm : ∀ x ∈ I, f x ∈ B)
    (h : ∀ k ∈ B, ∀ J ⊆ I, (∀ x ∈ J, f x = k) → (J.card:ℝ) ≤ cost k) :
    (I.card:ℝ) ≤ ∑ k ∈ B, cost k := by
  classical
  rw [card_eq_sum_card_fiberwise (f:=f) (t:=B) (s:=I) (fun _ hx => hm _ hx),Nat.cast_sum]
  exact sum_le_sum fun k hk => h k hk _ (filter_subset _ I) fun _ hx => (mem_filter.mp hx).2

lemma card_equal_groups (f : ι → κ) (B : Finset κ) (hm : ∀ x ∈ I, f x ∈ B)
    (h : ∀ k ∈ B, ∀ J ⊆ I, (∀ x ∈ J, f x = k) → (J.card:ℝ) ≤ H) :
    (I.card:ℝ) ≤ (B.card:ℝ)*H := by
  simpa only [sum_const,nsmul_eq_mul] using card_groups f B (fun _ => H) hm h

lemma card_image_bound (f : ι → κ) [DecidableEq κ]
    (h : ∀ J ⊆ I, Set.InjOn f (↑J) → (J.card:ℝ) ≤ H) :
    ((I.image f).card:ℝ) ≤ H := by
  classical
  rcases I.eq_empty_or_nonempty with e|e
  · rw [e,image_empty]
    exact h _ (empty_subset _) (by simp)
  haveI : Nonempty ι := ⟨e.choose⟩
  have hh (k : κ) (hk : k ∈ I.image f) : ∃ x ∈ I, f x = k := mem_image.mp hk
  choose! g hg he using hh
  have hi : Set.InjOn g ↑(I.image f) :=
    fun x hx y hy e => (he x hx).symm.trans ((congrArg f e).trans (he y hy))
  have hj : Set.InjOn f ↑((I.image f).image g) := by
    intro x hx y hy e
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    rw [he u hu,he v hv] at e;rw [e]
  rw [← card_image_of_injOn hi]
  exact h _ (image_subset_iff.mpr hg) hj

end Runner
