import Orbit.SignedBlocks
import Orbit.CrossRows

noncomputable section
open Finset
namespace Runner
namespace Trio.Plot

def Near (S : Finset ℕ) (L : ℕ) (u : Cell) (q : Row) :=
  ∃ v ∈ project S, dot v q = 0 ∧ u.2.2=v.2.2 ∧ Block S L u v ∧ u≠v

def Valid (A : Finset ℤ) (u : Cell) (q : Row) :=
  full q ∧ q ∈ A ×ˢ A ×ˢ A ∧ dot u q = 0

variable {S : Finset ℕ} {A : Finset ℤ} {L : ℕ} {q r : Row} {u v : Cell}

lemma key_block (hf : full q) (hu : dot u q=0) (hv : dot v q=0)
    (hz : u.2.2=v.2.2) (hk : key S L q u = key S L q v) : Block S L u v := by
  have e : q.1*u.1 + q.2.1*u.2.1 = q.1*v.1 + q.2.1*v.2.1 := by
    rw [dot,dir,hz] at hu
    exact add_right_cancel (hu.trans hv.symm)
  unfold key at hk
  have tx : oriented S L q.1 u.1 = oriented S L q.1 v.1 := by
    rcases le_total (q.1*u.1) (q.1*v.1) with h|h
    · have h₁ := ordered (S:=S) (L:=L) hf.1 h
      have h₂ := ordered (S:=S) (L:=L) (i:=v.2.1) (j:=u.2.1) hf.2.1 (by omega)
      omega
    have h₁ := ordered (S:=S) (L:=L) hf.1 h
    have h₂ := ordered (S:=S) (L:=L) (i:=u.2.1) (j:=v.2.1) hf.2.1 (by omega)
    omega
  exact ⟨oriented_eq tx,oriented_eq (a:=q.2.1) (by omega)⟩

lemma far_inj (hu : Valid A u q) (hv : Valid A v r) (hp : v ∈ project S)
    (hn : ¬ Near S L u q)
    (e : (q,u.2.2,key S L q u)=(r,v.2.2,key S L r v)) : u=v := by
  obtain ⟨rfl,hz,hk⟩ := Prod.mk.inj e |>.imp_right Prod.mk.inj
  by_contra ne
  exact hn ⟨_,hp,hv.2.2,hz,key_block hu.1 hu.2.2 hv.2.2 hz hk,ne⟩

end Trio.Plot
end Runner
