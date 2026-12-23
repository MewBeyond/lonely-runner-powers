import Orbit.DyadicRows

/-! Count distinct directions. One representative per direction suffices,
with no uniqueness requirement on the divisors witnessing admissibility. -/

noncomputable section
open Finset
namespace Runner
namespace Directions
open Rational

variable {ι : Type*} {I : Finset ι} {h i j : ℕ} {Y : Line}

def Separate (I : Finset ι) (r : ι → Line) :=
  ∀ x ∈ I, ∀ y ∈ I, wedge (r x) (r y) = 0 → x=y

lemma tiny_tile (r : ι → Line) (hs : ∀ x ∈ I, size (r x) ≤ 1) (hi : Separate I r) :
    I.card ≤ 9 := by
  let B : Finset Line := Icc (-1) 1 ×ˢ Icc (-1) 1
  have hm : Set.MapsTo r ↑I ↑B := by
    intro x hx
    obtain ⟨hx,hy⟩ := max_le_iff.mp (hs x hx)
    exact mem_product.mpr ⟨mem_Icc.mpr (by omega),mem_Icc.mpr (by omega)⟩
  have he : Set.InjOn r ↑I := by
    intro x hx y hy e
    apply hi x hx y hy
    rw [e,wedge,mul_comm,sub_self]
  have hh := card_le_card_of_injOn r hm he
  unfold B at hh
  rw [card_product,Int.card_Icc] at hh
  exact hh

theorem count (P₀ : Rational.P) (hg : 3 ≤ h) (he : h ≤ 4) (hj : i ≤ j)
    (hy : prim Y) (r : ι → Line) (hs : ∀ x ∈ I, Admits h (2^i) (2^j) Y (r x))
    (hi : Separate I r) :
    (I.card:ℝ) ≤ 2^26 * (j+2)^2 * bp (2*i/h) := by
  classical
  have hn : (0:ℝ) ≤ 2*i/h := by positivity
  rcases I.eq_empty_or_nonempty with h0|h0
  · rw [h0,card_empty,Nat.cast_zero];have := bp_pos (2*i/h);positivity
  rcases eq_zero_or_pos i with rfl|hip
  · have h9 := tiny_tile r (fun x hx => by simpa using (hs x hx).1) hi
    have hb := one_le_bp hn
    have h10 : (9:ℝ) ≤ 2^26*((j:ℝ)+2)^2 := by
      nlinarith only [Nat.cast_nonneg (α:=ℝ) j,sq_nonneg (j:ℝ)]
    exact (show (I.card:ℝ) ≤ 9 by exact_mod_cast h9).trans
      (h10.trans (le_mul_of_one_le_right (by linarith) hb))
  obtain ⟨s,hs'⟩ := hy.pivot
  let C : Chart := ⟨Y,s,hs'⟩
  have hw : 2 ≤ 2^i := le_self_pow₀ (by decide) hip.ne'
  have hex (x : ι) (hx : x ∈ I) := make_leaf (C:=C) (hs x hx) hw
  haveI : Nonempty (Leaf C h (2^i) (2^j)) := ⟨(hex _ h0.choose_spec).choose⟩
  choose! f hf using hex
  have he' (x) (hx : x ∈ I) (y) (hy : y ∈ I) (e : wedge (f x).row (f y).row = 0) :
      x=y := hi x hx y hy (by rwa [hf _ hx,hf _ hy] at e)
  have hf' : Set.InjOn f ↑I := by
    intro x hx y hy e
    exact he' x hx y hy (by rw [e,wedge,mul_comm,sub_self])
  rw [← card_image_of_injOn hf']
  apply row_total P₀ hg he hj
  intro a ha b hb e h
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
  exact e (congrArg _ (he' _ hx _ hy h))

end Directions
end Runner
