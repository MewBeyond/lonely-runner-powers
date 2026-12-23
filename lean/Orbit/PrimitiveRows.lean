import Orbit.Contact
import Orbit.ThickNumbers

noncomputable section
open Finset
namespace Runner
namespace Rational

def mult (n : ℕ) (x : Line) : Line := (n*x.1,n*x.2)
def prim (x : Line) : Prop := IsCoprime x.1 x.2
def size (x : Line) := max x.1.natAbs x.2.natAbs
def divisor (x : Line) := Int.gcd x.1 x.2
def normRow (x : Line) : Line := (x.1 / divisor x,x.2 / divisor x)

variable {x y : Line} {n : ℕ}

lemma prim.pivot (h : prim x) : ∃ s, pair s x = 1 := by
  obtain ⟨s,t,e⟩ := h
  exact ⟨(s,t),e⟩

lemma row_again (x : Line) : mult (divisor x) (normRow x) = x :=
  Prod.ext (Int.mul_ediv_cancel' (Int.gcd_dvd_left ..))
    (Int.mul_ediv_cancel' (Int.gcd_dvd_right ..))

lemma div_pos_row (h : x ≠ 0) : 0 < divisor x := by
  rw [divisor,Int.gcd_pos_iff]
  by_contra! e
  exact h (Prod.ext e.1 e.2)

lemma div_prim (h : x ≠ 0) : prim (normRow x) := by
  have he := congrArg divisor (row_again x)
  rw [show divisor (mult (divisor x) (normRow x)) =
      (divisor x:ℤ).natAbs * divisor (normRow x) from Int.gcd_mul_left .., Int.natAbs_natCast] at he
  exact Int.isCoprime_iff_gcd_eq_one.mpr
    (Nat.eq_of_mul_eq_mul_left (div_pos_row h) (he.trans (Nat.mul_one _).symm))

lemma mult_size (n : ℕ) (x : Line) : size (mult n x) = n*size x := by
  simp only [size,mult,Int.natAbs_mul,Int.natAbs_natCast]
  rw [Nat.mul_max_mul_left]

lemma size_pos (h : x ≠ 0) : 0 < size x := by
  rw [size,lt_max_iff,Int.natAbs_pos,Int.natAbs_pos]
  by_contra! e
  exact h (Prod.ext e.1 e.2)

lemma mult_pair (n : ℕ) (x y : Line) : pair (mult n x) y = n*pair x y := by
  simp only [mult,pair];ring

lemma mult_wedge (m n : ℕ) (x y : Line) :
    wedge (mult m x) (mult n y) = (m:ℤ)*n*wedge x y := by
  simp only [mult,wedge];ring

lemma mult_len (n : ℕ) (x : Line) : eucl (mult n x) = n*eucl x := by
  have h := eucl_sq (mult n x)
  simp only [mult,Int.cast_mul,Int.cast_natCast] at h
  have hn := mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (eucl_nn x)
  apply (sq_eq_sq₀ (eucl_nn _) hn).mp
  rw [mult,h,mul_pow _ (eucl x),eucl_sq]
  ring

lemma eucl_two (x : Line) : eucl x^2 ≤ 2*(size x:ℝ)^2 := by
  have h (z : ℤ) (hz : z.natAbs ≤ size x) : (z:ℝ)^2 ≤ (size x:ℝ)^2 := by
    have g := Nat.cast_le (α:=ℝ) |>.mpr hz
    rw [Int.cast_natAbs,Int.cast_abs] at g
    rw [← sq_abs]
    gcongr
  rw [eucl_sq]
  linarith only [h x.1 (le_max_left ..),h x.2 (le_max_right ..)]

end Rational
end Runner
