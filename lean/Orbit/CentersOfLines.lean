import Orbit.PrimitiveRows
import Orbit.SectorLimit

noncomputable section
open Finset
namespace Runner
namespace Sectors
open Rational

def coords (v w : ℕ) : Line := (v,w)
def base (v w : ℕ) : Line := coords (red v w) (red w v)
def center (v w : ℕ) (r : Line) := (pair r (coords v w)).natAbs

variable {v w : ℕ} {r s : Line}

lemma base_prim (hv : 0 < v) (w : ℕ) : prim (base v w) := (red_cop hv w).isCoprime

lemma center_scaled (v w : ℕ) (r : Line) :
    center v w r = Nat.gcd v w * (pair r (base v w)).natAbs := by
  have he : pair r (coords v w) = (Nat.gcd v w:ℤ)*pair r (base v w) := by
    simp only [coords,base,pair]
    rw [mul_add,mul_left_comm _ r.1,mul_left_comm _ r.2,
      mul_comm (↑(Nat.gcd v w):ℤ),mul_comm (↑(Nat.gcd v w):ℤ),← Nat.cast_mul,
      ← Nat.cast_mul,red_mul,red_mul']
  rw [center,he,Int.natAbs_mul,Int.natAbs_natCast]

lemma prim_div (hr : prim r) (h : wedge r s=0) (x : Line) :
    pair r x ∣ pair s x := by
  obtain ⟨y,hy⟩ := hr.pivot
  refine ⟨pair y s,?_⟩
  simp only [pair] at hy ⊢
  rw [wedge] at h
  linear_combination -(s.1*x.1+s.2*x.2)*hy+(x.2*y.1-x.1*y.2)*h

lemma prim_center (hr : prim r) (hs : prim s) (h : wedge r s = 0) (v w : ℕ) :
    center v w r = center v w s := by
  have h' : wedge s r=0 := by rw [wedge] at *;linear_combination -h
  exact Nat.dvd_antisymm (Int.natAbs_dvd_natAbs.mpr (prim_div hr h _))
    (Int.natAbs_dvd_natAbs.mpr (prim_div hs h' _))

end Sectors
end Runner
