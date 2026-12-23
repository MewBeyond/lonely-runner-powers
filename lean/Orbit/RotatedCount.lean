import Orbit.CycleCoordinates

noncomputable section
open Finset
namespace Runner
namespace Sectors
open Trio

variable {S : Finset ℕ} {I : Finset Cell} {h j : ℕ}

lemma rotate_count (P₀ : Rational.P) (e : Level h j) (H : ValGap h S) (hs : PosSet S)
    (sub : I ⊆ project S) (f : Cell → Cell) (hi : Function.Injective f)
    (hm : ∀ u ∈ project S, f u ∈ project S)
    (ht : ∀ u ∈ I, detected h j (f u)) :
    (I.card:ℝ) ≤ (S.card:ℝ)^2*allFees h j := by
  rw [← card_image_of_injective I hi]
  apply oriented_count P₀ e H hs (image_subset_iff.mpr (fun _ g => hm _ (sub g)))
  intro v hv
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
  exact ht u hu

lemma detected_count (P₀ : Rational.P) (e : Level h j) (H : ValGap h S) (hs : PosSet S)
    (sub : I ⊆ positions S j) (ht : ∀ u ∈ I, ¬ allTiny h j u) :
    (I.card:ℝ) ≤ (S.card:ℝ)^2*(3*allFees h j) := by
  let R := (S.card:ℝ)^2*allFees h j
  have hi : I ⊆ project S := fun _ g => (pos_iff.mp (sub g)).1
  rw [show (S.card:ℝ)^2*(3*allFees h j)=R+(R+R) by unfold R; ring]
  apply card_cases (detected h j)
  · exact fun _ b => oriented_count P₀ e H hs (Subset.trans b hi)
  intro J hj hn
  apply card_cases (fun u => detected h j (cycle u))
  · exact fun _ b => rotate_count P₀ e H hs (Subset.trans b (Subset.trans hj hi))
      cycle cycle_inj (fun _ hh => cycle_project hh)
  intro K hk hk'
  refine rotate_count P₀ e H hs (Subset.trans hk (Subset.trans hj hi))
    (cycle ∘ cycle) (cycle_inj.comp cycle_inj) (fun _ g => cycle_project (cycle_project g)) ?_
  intro u hu
  have hg := hj (hk hu)
  have hd := one_large e.active (pos_iff.mp (sub hg)).2 (ht u hg)
  exact (hd.resolve_left (hn u (hk hu))).resolve_left (hk' _ hu)

end Sectors
end Runner
