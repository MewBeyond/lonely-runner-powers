import Orbit.PlotLinks
import Orbit.CountingTools

noncomputable section
open Finset
namespace Runner
namespace Trio.Plot

variable {S : Finset ℕ} {A : Finset ℤ} {L : ℕ} {I : Finset Cell} {f : Cell → Row}

lemma far_count (hp : I ⊆ project S)
    (hf : ∀ u ∈ I, Valid A u (f u)) (hn : ∀ u ∈ I, ¬ Near S L u (f u)) :
    I.card ≤ A.card^3*S.card*(4*(S.card/L)+1) := by
  let B := (A ×ˢ A ×ˢ A) ×ˢ S ×ˢ band (2*(S.card/L))
  let g := fun u : Cell => (f u,u.2.2,key S L (f u) u)
  have hg : Set.MapsTo g ↑I ↑B := by
    intro u e
    exact mem_product.mpr ⟨(hf _ e).2.1,mem_product.mpr
      ⟨mem_project.mp (hp e) Slot.z,key_range (hp e)⟩⟩
  have hi : Set.InjOn g ↑I :=
    fun _ e _ b => far_inj (hf _ e) (hf _ b) (hp b) (hn _ e)
  refine (card_le_card_of_injOn g hg hi).trans_eq ?_
  simp only [B,card_product,band_card]
  ring

lemma near_count (hp : I ⊆ project S) (hl : 0 < L)
    (hf : ∀ u ∈ I, Valid A u (f u)) (hn : ∀ u ∈ I, Near S L u (f u)) :
    I.card ≤ S.card^2 * A.card^2 * L^2 := by
  classical
  have h : ∀ u ∈ I, ∃ v, Link S L u v (f u) := hn
  choose! v hv using h
  let B := S ×ˢ S ×ˢ A ×ˢ A ×ˢ range L ×ˢ range L
  let g := fun u => token S L u (v u) (f u)
  have hg : Set.MapsTo g ↑I ↑B := by
    intro u e
    obtain ⟨ha,hb⟩ := mem_product.mp (hf _ e).2.1
    have he := mem_project.mp (hp e)
    change g u ∈ B
    simp only [B,mem_product,g,token,mem_range]
    exact ⟨he Slot.x,he Slot.y,ha,(mem_product.mp hb).2,Nat.mod_lt _ hl,Nat.mod_lt _ hl⟩
  have hi : Set.InjOn g ↑I :=
    fun _ e _ b => near_inj (hf _ e) (hf _ b) (hv _ e) (hv _ b)
  refine (card_le_card_of_injOn g hg hi).trans_eq ?_
  simp only [B,card_product,card_range]
  ring

lemma packing (hp : I ⊆ project S) (hl : 0 < L)
    (h : ∀ u ∈ I, ∃ q, Valid A u q) :
    (I.card:ℝ) ≤ ↑(S.card^2*A.card^2*L^2:ℕ) + ↑(A.card^3*S.card*(4*(S.card/L)+1):ℕ) := by
  choose! f hf using h
  apply card_cases (fun u => Near S L u (f u))
  · exact fun _ e hb => Nat.cast_le.mpr (near_count (Subset.trans e hp) hl (fun _ g => hf _ (e g)) hb)
  exact fun _ e hb => Nat.cast_le.mpr (far_count (Subset.trans e hp) (fun _ g => hf _ (e g)) hb)

end Trio.Plot
end Runner
