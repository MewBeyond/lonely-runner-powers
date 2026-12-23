import Orbit.ListIndex
import Orbit.ThreeSlots
import Orbit.SignedAlphabet

noncomputable section
open Finset
namespace Runner
namespace Trio.Plot

def chunk (S : Finset ℕ) (L i : ℕ) := indexOf S i / L
def oriented (S : Finset ℕ) (L : ℕ) (a : ℤ) (i : ℕ) : ℤ :=
  if 0 < a then chunk S L i else -(chunk S L i:ℤ)
def key (S : Finset ℕ) (L : ℕ) (q : Row) (u : Cell) :=
  oriented S L q.1 u.1 - oriented S L q.2.1 u.2.1
def Block (S : Finset ℕ) (L : ℕ) (u v : Cell) :=
  chunk S L u.1 = chunk S L v.1 ∧ chunk S L u.2.1 = chunk S L v.2.1

variable {S : Finset ℕ} {L i j : ℕ} {a : ℤ} {u v : Cell}

lemma ordered (ha : a ≠ 0) (h : a*i ≤ a*j) :
    oriented S L a i ≤ oriented S L a j := by
  have hm : Monotone (chunk S L) :=
    fun _ _ e => Nat.div_le_div_right (indexOf_mono S e)
  rcases ha.lt_or_gt with hn|hp
  · simp only [oriented,if_neg hn.not_gt,neg_le_neg_iff,Int.ofNat_le]
    exact hm (by exact_mod_cast (Int.mul_le_mul_left_of_neg hn).mp h)
  simp only [oriented,if_pos hp,Int.ofNat_le]
  exact hm (by exact_mod_cast Int.le_of_mul_le_mul_left h hp)

lemma oriented_eq (e : oriented S L a i = oriented S L a j) : chunk S L i = chunk S L j := by
  unfold oriented at e
  split at e <;> omega

lemma oriented_bound (hi : i ∈ S) (a : ℤ) : (oriented S L a i).natAbs ≤ S.card/L := by
  unfold oriented
  split <;> simp only [Int.natAbs_neg,Int.natAbs_natCast] <;>
    exact Nat.div_le_div_right (mem_Icc.mp (indexOf_range hi)).2

lemma key_range {q : Row} (hu : u ∈ project S) : key S L q u ∈ band (2*(S.card/L)) := by
  rw [band_nat,key]
  have hx := oriented_bound (L:=L) (mem_project.mp hu Slot.x) q.1
  have hy := oriented_bound (L:=L) (mem_project.mp hu Slot.y) q.2.1
  simp only [at₃] at hx hy
  omega

lemma recover (hi : i ∈ S) (hj : j ∈ S) (e : chunk S L i = chunk S L j)
    (q : indexOf S i % L = indexOf S j % L) : i=j := by
  apply indexOf_inj S hi hj
  unfold chunk at e
  exact (Nat.div_add_mod (indexOf S i) L).symm.trans
    (by rw [e,q,Nat.div_add_mod])

end Trio.Plot
end Runner
