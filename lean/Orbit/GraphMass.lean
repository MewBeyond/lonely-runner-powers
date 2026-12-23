import Orbit.RelationGraph

noncomputable section
open Finset
namespace Runner
namespace Graphs.Graph

variable (G : Graph) {δ : ℝ}

lemma defects_total (δ : ℝ) :
    ∑ u ∈ G.S, G.defects δ (G.neighborhood u) ≤ δ^2*G.places^3/128 := by
  simp_rw [fun u => G.defective_expand δ _ (G.neighbors_sub u)]
  have h0 : 0 ≤ G.bar δ := by rw [bar];have := G.places_pos;positivity
  rw [sum_comm]
  refine le_trans (b:=∑ _x ∈ G.S, ∑ _y ∈ G.S, G.bar δ) ?_ ?_
  · refine sum_le_sum fun x _ => ?_
    rw [sum_comm]
    refine sum_le_sum fun y _ => ?_
    by_cases he : G.poor δ x y
    · simp only [if_pos he,sum_boole]
      exact le_of_lt he
    simpa only [if_neg he,sum_const_zero] using h0
  simp only [sum_const,nsmul_eq_mul,bar,places]
  exact le_of_eq (by ring)

lemma defects_nn (δ : ℝ) (A : Finset ℤ) : 0 ≤ G.defects δ A :=
  sum_nonneg fun _ _ => Nat.cast_nonneg _

variable {G}

lemma second_moment (hd : 0 < δ) (he : G.density δ) :
    δ^2*G.places^3 ≤ ∑ u ∈ G.S, ((G.neighborhood u).card:ℝ)^2 := by
  let k := G.places
  have h := sum_nonneg (s:=G.S) fun u _ => sq_nonneg (((G.neighborhood u).card:ℝ)-δ*k)
  simp only [sub_sq,sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,
    sum_const,nsmul_eq_mul] at h
  change δ*k^2 ≤ _ at he
  have hk : 0 < k := G.places_pos
  change δ^2*k^3 ≤ _
  rw [show (G.S.card:ℝ) = k from rfl] at h
  linarith only [h,mul_le_mul_of_nonneg_right he (mul_pos hd hk).le]

lemma good_neighborhood (hd : 0 < δ) (he : G.density δ) :
    ∃ A ⊆ G.S, δ^2*G.places^2/2 + 64*G.defects δ A ≤ (A.card:ℝ)^2 := by
  have h : ∑ u ∈ G.S, (δ^2*G.places^2/2 + 64*G.defects δ (G.neighborhood u)) ≤
      ∑ u ∈ G.S, ((G.neighborhood u).card:ℝ)^2 := by
    rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,show (G.S.card:ℝ)=G.places from rfl]
    linarith only [second_moment hd he,G.defects_total δ]
  obtain ⟨u,_,hu⟩ := exists_le_of_sum_le G.positive h
  exact ⟨_,G.neighbors_sub u,hu⟩

end Graphs.Graph
end Runner
