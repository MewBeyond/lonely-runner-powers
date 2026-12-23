import Orbit.RareDirections
import Orbit.CountingTools

noncomputable section
open Finset
namespace Runner
namespace Directions
open Rational

variable {C : Chart} {h W U D : ℕ} {I : Finset (Leaf C h W U)}

lemma Distinct.sub (hi : Distinct I) {J : Finset (Leaf C h W U)} (hj : J ⊆ I) : Distinct J :=
  fun x hx y hy => hi x (hj hx) y (hj hy)

lemma cluster_count (P₀ : Rational.P) (b : Room h W U D) (hc : Cluster D I) :
    (I.card:ℝ) ≤ 1540*scale h W D*cost U := by
  refine le_trans (b:=1536*scale h W D*cost U+scale h W D+1+1) ?_ ?_
  · apply card_cases prominent
    · intro J hj hg
      apply card_cases (fun l => 1 ≤ (C.frame b.dp).len l.α)
      · intro K hk hv
        apply card_cases (fun l : Leaf C h W U => ∀ p : ℕ, p ∈ l.R.primeFactors → scale h W D < ↑p)
        · intro L hl hh
          exact regular_count P₀ b (hc.sub ((hl.trans hk).trans hj))
            (fun l h => ⟨hv _ (hl h),hh l h⟩) (fun l h => hg l (hk (hl h)))
        intro L hl hh
        push Not at hh
        exact tiny_count b (hc.sub ((hl.trans hk).trans hj)) hh
      intro K hk hv
      exact_mod_cast one_short b (hc.sub (hk.trans hj)) (fun l h => lt_of_not_ge (hv l h))
    intro J hj hg
    exact_mod_cast one_faint (hc.sep.sub hj) hg
  have h1 := b.scale_ge
  linarith only [h1,le_mul_of_one_le_right (scale_pos h W D).le (cost_ge b.up)]

lemma initial_count (P₀ : Rational.P) (b : Room h W U D)
    (hi : Distinct I) (he : ∀ l ∈ I, l.D = D) :
    (I.card:ℝ) ≤ 2^17*scale h W D*cost U := by
  have ht := card_equal_groups (I:=I) (H:=1540*scale h W D*cost U)
    (fun l => tile W l.row) tiles (fun l _ => tile_mem b.wp l.small)
  refine le_trans (ht ?_) ?_
  · intro _ _ J hj hg
    exact cluster_count P₀ b ⟨hi.sub hj,fun l hl => he l (hj hl),
      fun x hx y hy => (hg x hx).trans (hg y hy).symm⟩
  rw [tiles_card]
  push_cast
  have h' := cost_ge b.up
  linarith only [mul_nonneg (scale_pos h W D).le (show 0 ≤ cost U by linarith)]

end Directions
end Runner
