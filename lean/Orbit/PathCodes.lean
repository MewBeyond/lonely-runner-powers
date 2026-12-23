import Orbit.GraphCore

noncomputable section
open Finset
namespace Runner
namespace Graphs.Graph

abbrev Path := Σ _t : ℤ, ℤ × ℤ
abbrev Code := ℤ × ℤ × ℤ × ℤ
def code (G : Graph) (x y : ℤ) (p : Path) : Code :=
  (G.value x p.2.1,G.value p.1 p.2.1,G.value p.1 p.2.2,G.value y p.2.2)
def decode (z : Code) := z.1 - z.2.1 + z.2.2.1 - z.2.2.2
def paths (G : Graph) (δ : ℝ) (A : Finset ℤ) (x y : ℤ) :=
  (G.middle δ A x y).sigma fun t => G.together x t ×ˢ G.together y t
def codes (G : Graph) (δ : ℝ) (A : Finset ℤ) (x y : ℤ) :=
  (G.paths δ A x y).image (G.code x y)
def alphabet (G : Graph) := G.P ×ˢ G.P ×ˢ G.P ×ˢ G.P

variable {G : Graph} {x y : ℤ} {z : Code} {δ : ℝ} {S A : Finset ℤ}

lemma code_inj (G : Graph) (x y : ℤ) : Function.Injective (G.code x y) := by
  rintro ⟨t,u,v⟩ ⟨r,i,j⟩ h
  simp only [code,value,Prod.mk.injEq,add_right_inj,mul_right_inj' G.right] at h
  obtain ⟨e,h,-,g⟩ := h
  subst i j
  rw [add_left_inj,mul_right_inj' G.left] at h
  rw [h]

lemma decoded (hz : z ∈ G.codes δ A x y) : decode z = G.a*(x-y) := by
  obtain ⟨p,-,rfl⟩ := mem_image.mp hz
  simp only [decode,code,value];ring

lemma in_alphabet (hz : z ∈ G.codes δ A x y) : z ∈ G.alphabet := by
  obtain ⟨⟨t,u,v⟩,hp,rfl⟩ := mem_image.mp hz
  simp only [paths,mem_sigma,mem_product] at hp
  obtain ⟨-,hu,hv⟩ := hp
  obtain ⟨-,e,f⟩ := mem_filter.mp hu
  obtain ⟨-,g,i⟩ := mem_filter.mp hv
  simp only [alphabet,mem_product,code]
  exact ⟨(mem_filter.mp e).2,(mem_filter.mp f).2,(mem_filter.mp i).2,(mem_filter.mp g).2⟩

lemma Core.paths_lower (h : G.Core δ A S) (hx : x ∈ S) (hy : y ∈ S) :
    δ*G.places/4*G.bar δ^2 ≤ (G.codes δ A x y).card := by
  rw [codes,card_image_of_injOn (G.code_inj x y).injOn,paths,card_sigma,Nat.cast_sum]
  refine le_trans (mul_le_mul_of_nonneg_right (h.enough x hx y hy) (sq_nonneg _)) ?_
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro t ht
  obtain ⟨h₁,h₂⟩ := mem_sdiff.mp ht
  rw [mem_union,not_or] at h₂
  have hx' : ¬G.poor δ x t := fun e => h₂.1 (mem_filter.mpr ⟨h₁,e⟩)
  have hy' : ¬G.poor δ y t := fun e => h₂.2 (mem_filter.mpr ⟨h₁,e⟩)
  rw [card_product,Nat.cast_mul,sq]
  exact mul_le_mul (le_of_not_gt hx') (le_of_not_gt hy')
    (by rw [bar];have := G.places_pos;positivity) (by positivity)

end Graphs.Graph
end Runner
