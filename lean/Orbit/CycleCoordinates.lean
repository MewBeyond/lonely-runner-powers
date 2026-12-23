import Orbit.PairCount
import Orbit.AlphabetPrice

noncomputable section
open Finset
namespace Runner
namespace Sectors
open Trio

def cycle {α : Type} (x : α × α × α) := (x.2.1,x.2.2,x.1)
lemma cycle_three {α : Type} (x : α × α × α) : cycle (cycle (cycle x)) = x := rfl
lemma cycle_inj {α : Type} : Function.Injective (@cycle α) :=
  fun _ _ e => congrArg (fun x => cycle (cycle x)) e

def allTiny (h j : ℕ) (u : Cell) := h=3 ∧ tiny j u

variable {q : Trio.Row} {u : Cell} {U h j : ℕ} {S : Finset ℕ}

lemma cycle_project (hu : u ∈ project S) : cycle u ∈ project S := by
  simpa only [project,mem_product,cycle,and_assoc,and_left_comm,and_comm] using hu

lemma cycle_list (hl : q ∈ listed u U) : cycle q ∈ listed (cycle u) U := by
  simp only [mem_listed,full,length₃,top₃,abs₃,max_le_iff,dot,dir,cycle] at *
  obtain ⟨⟨x,y,z⟩,⟨hx,hy,hz⟩,he⟩ := hl
  refine ⟨⟨y,z,x⟩,⟨hy,hz,hx⟩,?_⟩
  linarith only [he]

lemma cycle_prim (hp : content q=1) : content (cycle q)=1 := by
  simp only [cycle,content,gcd₃,abs₃] at hp ⊢
  rwa [← Nat.gcd_assoc,Nat.gcd_comm]

lemma certify (hl : q ∈ listed u (2^j)) (hp : content q=1)
    (hc : bp (2*discount h j) ≤ res h q.2.2.natAbs) : detected h j u := by
  obtain ⟨ha,hf,he⟩ := mem_listed.mp hl
  exact witness_exists ha hf hp he hc

lemma one_large (e : Active h) (hg : HasPrimitive u (2^j)) (ht : ¬ allTiny h j u) :
    detected h j u ∨ detected h j (cycle u) ∨ detected h j (cycle (cycle u)) := by
  obtain ⟨q,hl,hp⟩ := hg
  by_contra! hn
  have h₃ : h=3 := by
    rcases e with e|rfl
    · exact e
    exact False.elim (hn.1 (certify hl hp (by norm_num [discount,bp_zero,res_four])))
  subst h
  apply ht
  have small (r : Trio.Row) (x : Cell) (hr : r ∈ listed x (2^j)) (g : content r=1)
      (hs : ¬ detected 3 j x) : r.2.2 ∈ smallBox j := by
    obtain ⟨hb,hf,-⟩ := mem_listed.mp hr
    refine mem_filter.mpr ⟨alphabet_iff.mpr ⟨hf.2.2,
      (coord_length r Trio.Slot.z).trans hb⟩,?_⟩
    have h₀ := lt_of_not_ge (fun hc => hs (certify hr g hc))
    rw [show 2*discount 3 j = (j:ℝ)/32 by simp [discount];ring] at h₀
    exact h₀.le
  obtain ⟨-,hf,he⟩ := mem_listed.mp hl
  exact ⟨rfl,q,hf,mem_product.mpr ⟨small _ _ (cycle_list hl) (cycle_prim hp) hn.2.1,
    mem_product.mpr ⟨small _ _ (cycle_list (cycle_list hl)) (cycle_prim (cycle_prim hp)) hn.2.2,
      small _ _ hl hp hn.1⟩⟩,he⟩

end Sectors
end Runner
