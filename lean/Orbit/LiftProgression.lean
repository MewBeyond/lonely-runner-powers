import Orbit.CyclicImage

noncomputable section
open Finset
namespace Runner
namespace Graphs
open scoped Pointwise

variable {S : Finset ℤ} {r : ℝ} {n J : ℕ}
  {B : Finset (ZMod n)} {d : ZMod n}

lemma Model.linear (h : Model S n r B) {x y z : ℤ} {u v : ZMod n}
    (hx : related S r 2 x u) (hy : related S r 2 y v)
    (hz : related S r 2 z (u+v)) : z=x+y := by
  have he := related_add (related_add hx hy) (related_reverse hz)
  rw [add_neg_cancel] at he
  exact (sub_eq_zero.mp (related_small h.safe h.nonempty (by decide) he)).symm

lemma Model.step (h : Model S n r B) (hj : 2 ≤ J) (hd : d ≠ 0)
    (hf : ∀ i < J, (i:ZMod n)*d ∈ four B) :
    ∃ b : ℤ, b ≠ 0 ∧ ∀ i < J, (i:ℤ)*b ∈ diffs S 2 2 := by
  have he (i : ℕ) (hi : i<J) := h.lifts _ (hf i hi)
  choose! f hg using he
  have h₁ : related S r 2 (f 1) d := by simpa using hg 1 hj
  have hn : f 1 ≠ 0 := fun g => hd (related_zero (g ▸ h₁))
  refine ⟨f 1,hn,fun i hi => ?_⟩
  have hu : f i = (i:ℤ)*f 1 := by
    induction i with
    | zero =>
      have h₀ := hg 0 hi
      rw [Nat.cast_zero,zero_mul] at h₀
      simpa using related_small h.safe h.nonempty (by decide) h₀
    | succ i ih =>
      have h₂ := hg (i+1) hi
      rw [Nat.cast_add_one,add_mul,one_mul] at h₂
      have h3 := h.linear (hg i (by omega)) h₁ h₂
      rw [h3,ih (by omega),Nat.cast_add_one,add_mul,one_mul]
  rw [← hu]
  exact (hg i hi).1

lemma Model.oriented (h : Model S n r B) (hj : 2 ≤ J) (hd : d ≠ 0)
    (hf : ∀ i < J, (i:ZMod n)*d ∈ four B) :
    ∃ b : ℕ, 0 < b ∧ ∀ i < J, (i:ℤ)*b ∈ diffs S 2 2 := by
  obtain ⟨b,hb,he⟩ := h.step hj hd hf
  refine ⟨b.natAbs,Int.natAbs_pos.mpr hb,fun i hi => ?_⟩
  rw [Int.natCast_natAbs]
  rcases le_total 0 b with h'|h'
  · rw [abs_of_nonneg h'];exact he i hi
  obtain ⟨x,hx,y,hy,hz⟩ := mem_sub.mp (he i hi)
  rw [abs_of_nonpos h',mul_neg,← hz]
  exact mem_sub.mpr ⟨_,hy,_,hx,by ring⟩

end Graphs
end Runner
