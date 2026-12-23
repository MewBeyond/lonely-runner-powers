import Orbit.PrimitiveRows

noncomputable section
open Finset
namespace Runner
namespace Rational

/-- A complementary integral row for a primitive linear form. -/
structure Chart where
  Y : Line
  s : Line
  right : pair s Y = 1

namespace Chart
variable (C : Chart) {D : ℕ}
def axis : Line := (C.Y.2,-C.Y.1)

def frame (hD : 0 < D) : Frame where
  r := C.axis
  f := mult D C.s
  D := D
  pos := hD
  area := by
    have h := C.right
    simp only [pair] at h
    simp only [axis,mult,wedge]
    linear_combination (D:ℤ)*h

def coord (x : Line) (k : ℤ) : Line := (wedge x C.s,k)

lemma identity (x : Line) {k : ℤ} (hD : 0 < D) (h : pair x C.Y = D*k) :
    (C.frame hD).act (C.coord x k) = x := by
  have e := C.right
  simp only [pair] at h e
  apply Prod.ext
  · simp only [Frame.act,frame,axis,mult,coord,wedge]
    linear_combination x.1*e - C.s.1*h
  simp only [Frame.act,frame,axis,mult,coord,wedge]
  linear_combination x.2*e - C.s.2*h

lemma normalized {x : Line} {k : ℤ} (hD : 0 < D) (h : pair x C.Y = D*k) (hk : k ≠ 0) :
    ∃ (q : ℕ) (u : Line), 0 < q ∧ prim u ∧ u.2 ≠ 0 ∧
      mult q ((C.frame hD).act u) = x ∧ q*u.2=k := by
  let v := C.coord x k
  have hv : v ≠ 0 := fun e => hk (congrArg Prod.snd e)
  refine ⟨divisor v,normRow v,div_pos_row hv,div_prim hv,?_,?_,congrArg Prod.snd (row_again v)⟩
  · intro hz
    have hh : (divisor v:ℤ)*(normRow v).2 = k := congrArg Prod.snd (row_again v)
    exact hk (by rw [hz,mul_zero] at hh;exact hh.symm)
  have he : (C.frame hD).act (mult (divisor v) (normRow v)) = x := by
    rw [row_again];exact C.identity x hD h
  rw [← he]
  generalize normRow v = u
  simp only [mult,Frame.act]
  exact Prod.ext (by ring) (by ring)

lemma prime_link {x y : Line} {k l : ℤ}
    (hD : 0 < D) (hx : pair x C.Y = D*k) (hy : pair y C.Y = D*l) :
    wedge x y = D*(wedge x C.s*l-k*wedge y C.s) := by
  have h := (C.frame hD).wedge_act (C.coord x k) (C.coord y l)
  rw [C.identity _ hD hx,C.identity _ hD hy] at h
  exact h

end Chart
end Rational
end Runner
