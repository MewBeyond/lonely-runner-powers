import Orbit.WittDivisibility

noncomputable section
open Finset
namespace Runner
namespace Rational

lemma completeFlag {α : Line} (h : IsCoprime α.1 α.2) :
    ∃ β : Line, wedge α β = 1 := by
  obtain ⟨r,s,hs⟩ := h
  exact ⟨(-s,r),by simp [wedge,mul_comm α.1,mul_comm α.2,hs]⟩

namespace WittData
variable {p : ℕ} (D : WittData p)

def row (α : Line) (u v : D.K) := (α.1:D.K)*u + (α.2:D.K)*v

lemma first {α β : Line} (e : wedge α β = 1) (u v : D.K) :
    (β.2:D.K)*D.row α u v-(α.2:D.K)*D.row β u v = u := by
  have h : ((α.1:D.K)*β.2-(α.2:D.K)*β.1) = 1 := by
    have f := congrArg (fun n : ℤ => (n:D.K)) e
    simpa only [wedge,Int.cast_sub,Int.cast_mul,Int.cast_one] using f
  unfold row
  linear_combination u*h

/-- Read the mark (1,0) in the local quotient after Frobenius,
using the original lattice and a representative for each coordinate
modulo ξ^a. The inverse bracket is cleared on the second row. -/
def Column (α β : Line) (a j : ℕ) (x M : ℝ) :=
  ∃ (Z u v b c y : D.K), Z ∈ D.brackets ∧ D.ν (D.θ Z) = x/2 ∧
    b ∈ D.O ∧ c ∈ D.O ∧
    D.ξ^a ∣ D.row α u v - Z*b ∧
    D.ξ^a ∣ Z*D.row β u v - c ∧
    D.ξ^a ∣ u - D.ξ^j*y ∧ D.θ y ≠ 0 ∧ M = D.ν (D.θ y)

lemma reading {α β : Line} {a j : ℕ} {x M : ℝ}
    (e : wedge α β = 1) (h : D.Column α β a j x M) :
    Realizes p a j α.2 x M := by
  obtain ⟨Z,u,v,b,c,y,hz,hx,hb,hc,he,hf,hg,hn,hy⟩ := h
  have hd : D.ξ^a ∣ Z*(D.ξ^j*y)-(Z^2*((β.2:D.K)*b)+(α.2:D.K)*(-c)) := by
    have k := dvd_sub (dvd_sub (dvd_mul_of_dvd_right he ((β.2:D.K)*Z))
      (dvd_mul_of_dvd_right hf (α.2:D.K))) (dvd_mul_of_dvd_right hg Z)
    convert k using 1
    linear_combination -Z*(D.first e u v)
  exact ⟨D.prism,Z,(β.2:D.K)*b,-c,y,D.bracket hz hx,D.O.mul_mem (intCast_mem ..) hb,
    D.O.neg_mem hc,hd,hn,hy⟩

end WittData
end Rational
end Runner
