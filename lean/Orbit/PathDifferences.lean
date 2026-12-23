import Orbit.PathCodes
import Mathlib.Combinatorics.Additive.PluenneckeRuzsa

noncomputable section
open Finset
namespace Runner
namespace Graphs.Graph
open scoped Pointwise

variable {G : Graph} {S A : Finset ℤ} {δ : ℝ}

lemma Core.many_codes (h : G.Core δ A S) :
    ((S-S).card:ℝ)*(δ*G.places/4*G.bar δ^2) ≤ G.places^4 := by
  have he (d : ℤ) (hd : d ∈ S-S) : ∃ x ∈ S, ∃ y ∈ S, x-y=d := mem_sub.mp hd
  choose! x hx y hy hz using he
  let F := fun d => G.codes δ A (x d) (y d)
  have ho : (↑(S-S) : Set ℤ).PairwiseDisjoint F := by
    intro d hd v hv e
    apply disjoint_left.mpr
    intro z ha hb
    have g := (decoded ha).symm.trans (decoded hb)
    rw [hz d hd,hz v hv,mul_right_inj' G.left] at g
    exact e g
  have hk : (S-S).biUnion F ⊆ G.alphabet := by
    intro z h
    obtain ⟨d,_,hz⟩ := mem_biUnion.mp h
    exact in_alphabet hz
  have ht : ((S-S).biUnion F).card ≤ G.S.card^4 := by
    refine (card_le_card hk).trans ?_
    simp only [alphabet,card_product]
    exact (le_of_eq (by ring : G.P.card*(G.P.card*(G.P.card*G.P.card)) = G.P.card^4)).trans
      (Nat.pow_le_pow_left G.cap _)
  rw [card_biUnion ho] at ht
  have hu := Nat.cast_le (α:=ℝ) |>.mpr ht
  rw [Nat.cast_sum,Nat.cast_pow] at hu
  rw [← nsmul_eq_mul,← sum_const]
  exact (sum_le_sum fun d hd => h.paths_lower (hx d hd) (hy d hd)).trans hu

lemma Core.doubling (h : G.Core δ A S) :
    ((S-S).card:ℝ) * δ^6 ≤ 2^18*(S.card:ℝ) := by
  have hv := h.many_codes
  rw [bar] at hv
  have hp := G.places_pos
  have he : ((S-S).card:ℝ) * δ^5 ≤ 2^16*G.places := by
    apply le_of_mul_le_mul_right _ (pow_pos hp 3)
    linarith only [hv]
  linarith only [h.size,mul_le_mul_of_nonneg_right he h.positive.le]

lemma Core.nonempty (h : G.Core δ A S) : S.Nonempty :=
  card_pos.mp (Nat.cast_pos (α:=ℝ) |>.mp
    ((div_pos (mul_pos h.positive G.places_pos) (by norm_num)).trans_le h.size))

end Graphs.Graph
end Runner
