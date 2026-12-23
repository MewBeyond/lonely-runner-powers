import Orbit.SeparatedProjection
import Orbit.CountingTools

noncomputable section
open Finset
namespace Runner
namespace Graphs
open scoped Pointwise

lemma large_fibre {ι κ : Type*} (E : Finset ι) (B : Finset κ) (f : ι → κ)
    (hb : B.Nonempty) (hm : ∀ x ∈ E, f x ∈ B) :
    ∃ k ∈ B, ∃ F ⊆ E, E.card ≤ B.card*F.card ∧ ∀ x ∈ F, f x=k := by
  classical
  let t := fun k => E.filter (fun x => f x=k)
  obtain ⟨k,hk,hg⟩ := exists_max_image B (fun k => (t k).card) hb
  refine ⟨k,hk,t k,filter_subset ..,?_,fun _ hx => (mem_filter.mp hx).2⟩
  rw [card_eq_sum_card_fiberwise (f:=f) (t:=B) (s:=E) (fun _ hx => hm _ hx)]
  simpa only [sum_const,smul_eq_mul] using sum_le_sum hg

variable {S : Finset ℤ} {r : ℝ} {i n : ℕ}

def related (S : Finset ℤ) (r : ℝ) (i : ℕ) (x : ℤ) (w : ZMod n) :=
  x ∈ diffs S i i ∧ ∃ z : ℤ, (z : ZMod n) = w ∧ |r*x-z| < (i:ℝ)/6

lemma related_add {x y : ℤ} {u v : ZMod n} {j : ℕ}
    (h : related S r i x u) (g : related S r j y v) :
    related S r (i+j) (x+y) (u+v) := by
  obtain ⟨hx,z,hz,he⟩ := h
  obtain ⟨hy,t,ht,hf⟩ := g
  refine ⟨?_,z+t,by rw [Int.cast_add,hz,ht],?_⟩
  · obtain ⟨a,ha,b,hb,rfl⟩ := mem_sub.mp hx
    obtain ⟨c,hc,d,hd,rfl⟩ := mem_sub.mp hy
    rw [diffs,More,add_smul]
    exact mem_sub.mpr ⟨_,mem_add.mpr ⟨a,ha,c,hc,rfl⟩,_,mem_add.mpr ⟨b,hb,d,hd,rfl⟩,
      by ring⟩
  push_cast
  rw [show r*(x+y)-(z+t)=(r*x-z)+(r*y-t) by ring,add_div]
  exact lt_of_le_of_lt (abs_add_le ..) (add_lt_add he hf)

lemma related_reverse {x : ℤ} {u : ZMod n} (h : related S r i x u) :
    related S r i (-x) (-u) := by
  obtain ⟨hx,z,hz,he⟩ := h
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_sub.mp hx
  refine ⟨mem_sub.mpr ⟨b,hb,a,ha,by ring⟩,-z,by rw [Int.cast_neg,hz],?_⟩
  rwa [Int.cast_neg,Int.cast_neg,mul_neg,neg_sub_neg,abs_sub_comm]

lemma related_small (h : Avoids (diffs S 6 6) n r) (hs : S.Nonempty) {x : ℤ}
    (hi : i ≤ 6) (hx : related S r i x (0:ZMod n)) : x=0 := by
  obtain ⟨hx,z,hz,he⟩ := hx
  obtain ⟨k,rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
  rw [Int.cast_mul,Int.cast_natCast] at he
  exact h x (subset_diffs hs hi hx) k
    (he.trans_le (by linarith only [show (i:ℝ) ≤ 6 by exact_mod_cast hi]))

lemma related_zero {u : ZMod n} (h : related S r 2 0 u) : u=0 := by
  obtain ⟨-,z,rfl,e⟩ := h
  simp only [Int.cast_zero,mul_zero,zero_sub,abs_neg] at e
  have hz : z = 0 :=
    Int.abs_lt_one_iff.mp (by exact_mod_cast (show |(z:ℝ)| < 1 by norm_num at e;linarith))
  simp [hz]

end Graphs
end Runner
