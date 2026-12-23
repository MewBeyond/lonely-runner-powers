import Orbit.PlotKey

noncomputable section
open Finset
namespace Runner
namespace Trio.Plot

def Link (S : Finset ℕ) (L : ℕ) (u v : Cell) (q : Row) :=
  v ∈ project S ∧ dot v q = 0 ∧ u.2.2=v.2.2 ∧ Block S L u v ∧ u≠v

def token (S : Finset ℕ) (L : ℕ) (u v : Cell) (q : Row) :=
  (u.1,u.2.1,q.1,q.2.2,indexOf S v.1 % L,indexOf S v.2.1 % L)

variable {S : Finset ℕ} {A : Finset ℤ} {L : ℕ} {q r : Row} {u v t w : Cell}

lemma Link.line (hv : Link S L u v q) (hu : dot u q = 0) :
    q.1*((u.1:ℤ)-v.1)+q.2.1*((u.2.1:ℤ)-v.2.1) = 0 := by
  have h := hv.2.1
  rw [dot,dir,hv.2.2.1] at hu
  rw [dot,dir] at h
  rw [mul_sub,mul_sub]
  omega

lemma Link.distinct (hv : Link S L u v q) (hu : Valid A u q) :
    (u.2.1:ℤ)-v.2.1 ≠ 0 := by
  intro e
  have he := hv.line hu.2.2
  rw [e,mul_zero,add_zero,mul_eq_zero] at he
  obtain ⟨-,-,eqz,-,ne⟩ := hv
  exact ne (Prod.ext (Nat.cast_injective (sub_eq_zero.mp (he.resolve_left hu.1.1)))
    (Prod.ext (Nat.cast_injective (sub_eq_zero.mp e)) eqz))

lemma near_inj (hu : Valid A u q) (ht : Valid A t r)
    (hv : Link S L u v q) (hw : Link S L t w r)
    (e : token S L u v q = token S L t w r) : u=t := by
  simp only [token,Prod.mk.injEq] at e
  obtain ⟨ex,ey,ea,ec,px,py⟩ := e
  obtain ⟨-,-,-,blockV,-⟩ := id hv
  obtain ⟨-,-,-,blockW,-⟩ := id hw
  have vx : v.1=w.1 := recover (mem_project.mp hv.1 Slot.x) (mem_project.mp hw.1 Slot.x)
    (by rw [← blockV.1,← blockW.1,ex]) px
  have vy : v.2.1=w.2.1 := recover (mem_project.mp hv.1 Slot.y) (mem_project.mp hw.1 Slot.y)
    (by rw [← blockV.2,← blockW.2,ey]) py
  have he := hv.line hu.2.2
  rw [ea,ex,ey,vx,vy] at he
  have eb := mul_right_cancel₀ (hw.distinct ht)
    (add_left_cancel (he.trans (hw.line ht.2.2).symm))
  have hz := hu.2.2
  rw [dot,dir,ex,ey,ea,eb,ec] at hz
  exact Prod.ext ex (Prod.ext ey (Nat.cast_injective
    (mul_left_cancel₀ ht.1.2.2 (add_left_cancel (hz.trans ht.2.2.symm)))))

end Trio.Plot
end Runner
