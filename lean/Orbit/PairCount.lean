import Orbit.LastCoordinate

noncomputable section
open Finset
namespace Runner
namespace Sectors
open Trio

def detected (h j : ℕ) (u : Cell) := Nonempty (Witness h j u.1 u.2.1 u.2.2)

variable {S : Finset ℕ} {I J : Finset Cell} {h j v w : ℕ}

lemma single_pair (P₀ : Rational.P) (e : Level h j) (H : ValGap h S) (hs : PosSet S)
    (hv : v ∈ S) (hw : w ∈ S) (sub : J ⊆ project S)
    (hW : ∀ u ∈ J, detected h j u)
    (hp : ∀ u ∈ J, (u.1,u.2.1)=(v,w)) :
    (J.card:ℝ) ≤ allFees h j := by
  let f := fun u : Cell => u.2.2
  have hi : Set.InjOn f ↑J := by
    intro u hu t ht g
    have h₁ := (hp u hu).trans (hp t ht).symm
    exact Prod.ext (Prod.mk.inj h₁).1 (Prod.ext (Prod.mk.inj h₁).2 g)
  rw [← card_image_of_injOn hi]
  apply coordinates P₀ e H hs hv hw
  · exact image_subset_iff.mpr fun _ hu => mem_project.mp (sub hu) Trio.Slot.z
  intro z hz
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (hp u hu)
  exact hW _ hu

theorem oriented_count (P₀ : Rational.P) (e : Level h j) (H : ValGap h S) (hs : PosSet S)
    (sub : I ⊆ project S) (hW : ∀ u ∈ I, detected h j u) :
    (I.card:ℝ) ≤ (S.card:ℝ)^2*allFees h j := by
  rw [sq,← Nat.cast_mul,← card_product]
  apply card_equal_groups (fun u : Cell => (u.1,u.2.1))
  · intro u hu
    have h₁ := mem_project.mp (sub hu)
    exact mem_product.mpr ⟨h₁ Trio.Slot.x,h₁ Trio.Slot.y⟩
  rintro ⟨v,w⟩ hf J hJ hr
  exact single_pair P₀ e H hs (mem_product.mp hf).1 (mem_product.mp hf).2
    (Subset.trans hJ sub) (fun _ g => hW _ (hJ g)) hr

end Sectors
end Runner
