import Orbit.GraphMass

noncomputable section
open Finset
namespace Runner
namespace Graphs.Graph

variable {G : Graph} {δ : ℝ} {A S : Finset ℤ}

def middle (G : Graph) (δ : ℝ) (A : Finset ℤ) (x y : ℤ) :=
  A \ (G.load δ A x ∪ G.load δ A y)

structure Core (G : Graph) (δ : ℝ) (A S : Finset ℤ) : Prop where
  positive : 0 < δ
  subset : S ⊆ G.S
  size : δ*G.places/4 ≤ (S.card:ℝ)
  enough : ∀ x ∈ S, ∀ y ∈ S, δ*G.places/4 ≤ (G.middle δ A x y).card

lemma cut_bad (hk : δ*G.places/2 ≤ (A.card:ℝ)) (hd : 0 < δ)
    (h : 64*G.defects δ A ≤ (A.card:ℝ)^2) :
    ∃ S ⊆ A, δ*G.places/4 ≤ (S.card:ℝ) ∧
      ∀ x ∈ S, ((G.load δ A x).card:ℝ) ≤ A.card/4 := by
  let T := A.filter fun x => (A.card:ℝ)/4 < (G.load δ A x).card
  have hh : (T.card:ℝ)*(A.card/4:ℝ) ≤ G.defects δ A := by
    rw [← nsmul_eq_mul,← sum_const]
    refine le_trans (sum_le_sum (g:=fun x => ((G.load δ A x).card:ℝ))
      fun x hx => (mem_filter.mp hx).2.le) ?_
    exact sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun _ _ _ => Nat.cast_nonneg _
  have he : (T.card:ℝ) ≤ A.card/2 := by
    have h0 : 0 < (A.card:ℝ) := lt_of_lt_of_le (div_pos (mul_pos hd G.places_pos) (by norm_num)) hk
    apply le_of_mul_le_mul_right _ h0
    nlinarith only [h,hh,sq_nonneg (A.card:ℝ)]
  refine ⟨A \ T,sdiff_subset,?_,fun x hx => ?_⟩
  · have h₁ : ((A\T).card:ℝ) + T.card = A.card := by
      exact_mod_cast card_sdiff_add_card_eq_card (filter_subset _ A : T ⊆ A)
    linarith only [h₁,hk,he]
  obtain ⟨hx,hg⟩ := mem_sdiff.mp hx
  exact le_of_not_gt fun ht => hg (mem_filter.mpr ⟨hx,ht⟩)

lemma core_exists (hd : 0 < δ) (he : G.density δ) : ∃ A S, G.Core δ A S := by
  obtain ⟨A,hA,h⟩ := good_neighborhood hd he
  have hk : δ*G.places/2 ≤ (A.card:ℝ) := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [h,G.defects_nn δ A,mul_nonneg (sq_nonneg δ) (sq_nonneg G.places)]
  obtain ⟨S,hS,hs,hg⟩ := cut_bad hk hd
    (by linarith only [h,mul_nonneg (sq_nonneg δ) (sq_nonneg G.places)])
  refine ⟨A,S,hd,hS.trans hA,hs,fun x hx y hy => ?_⟩
  have hc : (A.card:ℝ) ≤ (G.middle δ A x y).card +
      ((G.load δ A x).card+(G.load δ A y).card) := by
    unfold middle
    exact_mod_cast card_le_card_sdiff_add_card.trans (Nat.add_le_add_left
      (card_union_le _ _) _)
  linarith only [hc,hg x hx,hg y hy,hk]

end Graphs.Graph
end Runner
