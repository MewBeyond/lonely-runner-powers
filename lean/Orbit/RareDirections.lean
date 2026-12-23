import Orbit.TagHeight

noncomputable section
open Finset
namespace Runner
namespace Directions
open Rational

variable {C : Chart} {h W U D : ℕ} {I : Finset (Leaf C h W U)}

lemma adjugate_bound {x y t : Line} (hx : size x ≤ W) (hy : size y ≤ W)
    (he : wedge x y ≠ 0) :
    size t ≤ W*(pair x t).natAbs + W*(pair y t).natAbs := by
  have h (a b z : ℤ) (ha : a.natAbs ≤ W) (hb : b.natAbs ≤ W)
      (e : wedge x y*z = a*pair x t-b*pair y t) :
      z.natAbs ≤ W*(pair x t).natAbs+W*(pair y t).natAbs := by
    refine le_trans (Nat.le_mul_of_pos_left z.natAbs (Int.natAbs_pos.mpr he)) ?_
    rw [← Int.natAbs_mul,e]
    apply le_trans (Int.natAbs_sub_le ..)
    rw [Int.natAbs_mul,Int.natAbs_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ ha) (Nat.mul_le_mul_right _ hb)
  obtain ⟨hx₁,hx₂⟩ := max_le_iff.mp hx
  obtain ⟨hy₁,hy₂⟩ := max_le_iff.mp hy
  exact max_le (h y.2 x.2 t.1 hy₂ hx₂ (by unfold wedge pair;ring))
    (h (-y.1) (-x.1) t.2 (by simpa using hy₁) (by simpa using hx₁)
      (by unfold wedge pair;ring))

lemma one_faint (hi : Distinct I) (hf : ∀ l ∈ I, ¬prominent l) : I.card ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  by_contra he
  have h := adjugate_bound (t:=C.Y) x.small y.small (hi _ hx _ hy he)
  have hh := lt_of_not_ge (hf x hx : ¬size C.Y ≤ _)
  have hg := lt_of_not_ge (hf y hy : ¬size C.Y ≤ _)
  linarith only [h,hh,hg]

lemma one_short (b : Room h W U D) (hc : Cluster D I)
    (hs : ∀ l ∈ I, (C.frame b.dp).len l.α < 1) : I.card ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  by_contra e
  have h := independent (hD:=b.dp) (hc.fixed x hx) (hc.fixed y hy) (hc.sep x hx y hy e)
  exact h.not_gt (mul_lt_one_of_nonneg_of_lt_one_left (Frame.len_nn ..) (hs _ hx) (hs _ hy).le)

lemma tiny_count (b : Room h W U D) (hc : Cluster D I)
    (hs : ∀ l ∈ I, ∃ p ∈ l.R.primeFactors, (p:ℝ) ≤ scale h W D) :
    (I.card:ℝ) ≤ scale h W D := by
  choose! f hf hg using hs
  have hi : Set.InjOn f ↑I :=
    fun x hx y hy e => hc.unique b.wp hx hy (hf x hx) (e.symm ▸ hf y hy)
  have hh : I.image f ⊆ Icc 1 ⌊scale h W D⌋₊ := by
    intro p hp
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hp
    exact mem_Icc.mpr ⟨(primeSet _ _ (hf l hl)).pos,Nat.le_floor (hg l hl)⟩
  have hm := card_le_card hh
  rw [card_image_of_injOn hi,Nat.card_Icc,Nat.add_sub_cancel] at hm
  exact (Nat.cast_le.mpr hm).trans (Nat.floor_le (scale_pos ..).le)

end Directions
end Runner
