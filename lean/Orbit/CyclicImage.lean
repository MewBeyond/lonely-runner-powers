import Orbit.RoundCodes

noncomputable section
open Finset
namespace Runner
namespace Graphs
open scoped Pointwise

variable {S A : Finset ℤ} {x y : ℤ} {r : ℝ} {n : ℕ}

lemma matching (hx : x ∈ S) (hy : y ∈ S) (e : hue r x = hue r y) :
    related S r 1 (x-y) ((pin r x:ZMod n) - (pin r y:ZMod n)) := by
  have h (z : ℤ) : (hue r z:ℝ) ≤ 6*(r*z-pin r z) ∧
      6*(r*z-pin r z) < hue r z+1 :=
    ⟨Nat.floor_le (mul_nonneg (by norm_num) (pin_error r z).1),Nat.lt_floor_add_one _⟩
  refine ⟨?_,pin r x - pin r y,by rw [Int.cast_sub],?_⟩
  · rw [diffs,More,one_smul]
    exact mem_sub.mpr ⟨x,hx,y,hy,rfl⟩
  have hu := h x
  rw [e] at hu
  have hv := h y
  rw [Int.cast_sub,Int.cast_sub,abs_lt]
  push_cast
  constructor <;> linarith only [hu.1,hu.2,hv.1,hv.2]

def samples (n : ℕ) (r : ℝ) (A : Finset ℤ) :=
  A.image (fun x => (pin r x : ZMod n))

lemma difference_lift (ha : A ⊆ S) (e : ∀ x ∈ A, ∀ y ∈ A, hue r x=hue r y)
    {d : ZMod n} (hd : d ∈ samples n r A - samples n r A) :
    ∃ t, related S r 1 t d := by
  obtain ⟨a,hg,b,hf,rfl⟩ := mem_sub.mp hd
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hg
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hf
  exact ⟨_,matching (ha hx) (ha hy) (e x hx y hy)⟩

def four {G : Type*} [AddCommGroup G] [DecidableEq G] (A : Finset G) := (A-A)+(A-A)

structure Model (S : Finset ℤ) (n : ℕ) (r : ℝ) (B : Finset (ZMod n)) : Prop where
  nonempty : S.Nonempty
  wide : S.card ≤ 6*B.card
  safe : Avoids (diffs S 6 6) n r
  lifts : ∀ d ∈ four B, ∃ t, related S r 2 t d

lemma model_exists (hs : S.Nonempty) (hn : n=4*(diffs S 6 6).card) :
    ∃ r B, Model S n r B := by
  have h1 := big_diff hs
  have h2 := card_pos.mpr hs
  obtain ⟨r,h⟩ := scalar_projection hn (by omega)
  obtain ⟨i,_,A,ha,hb,hc⟩ := large_fibre S (range 6) (hue r)
    (nonempty_range_iff.mpr (by decide)) (fun _ _ => hue_mem ..)
  have e (x) (hx : x ∈ A) (y) (hy : y ∈ A) := (hc x hx).trans (hc y hy).symm
  refine ⟨r,samples n r A,hs,?_,h,?_⟩
  · rw [samples,card_image_of_injOn]
    · rwa [card_range] at hb
    intro x hx y hy g
    have hg := matching (n:=n) (ha hx) (ha hy) (e x hx y hy)
    dsimp only at g
    rw [g,sub_self] at hg
    exact sub_eq_zero.mp (related_small h hs (by decide) hg)
  intro d hd
  rw [four,mem_add] at hd
  obtain ⟨x,hx,y,hy,rfl⟩ := hd
  obtain ⟨u,hu⟩ := difference_lift ha e hx
  obtain ⟨v,hv⟩ := difference_lift ha e hy
  have hw := related_add hu hv
  rw [show 1+1=2 by rfl] at hw
  exact ⟨u+v,hw⟩

end Graphs
end Runner
