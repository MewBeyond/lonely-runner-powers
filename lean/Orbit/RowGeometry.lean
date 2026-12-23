import Orbit.RealCosts

noncomputable section
open Finset
namespace Runner
namespace Rational

abbrev Line := ℤ × ℤ

def wedge (x y : Line) := x.1*y.2-x.2*y.1
def pair (x y : Line) := x.1*y.1+x.2*y.2
def eucl (x : Line) := Real.sqrt (((x.1:ℝ))^2+((x.2:ℝ))^2)
def mark : Line := (1,0)

structure Frame where
  r : Line
  f : Line
  D : ℕ
  pos : 0 < D
  area : wedge r f = D

variable {x y : Line}

lemma wedge_mul (x y : Line) : (wedge x y : ℝ) =
    (x.1 : ℝ)*y.2-x.2*y.1 := by simp [wedge]

lemma eucl_nn (x : Line) : 0 ≤ eucl x := Real.sqrt_nonneg _

lemma eucl_sq (x : Line) : eucl x^2 = (x.1:ℝ)^2+(x.2:ℝ)^2 :=
  Real.sq_sqrt (by positivity)

lemma wedge_area (x y : Line) : |(wedge x y:ℝ)| ≤ eucl x*eucl y := by
  have he : |(wedge x y:ℝ)|^2 + (pair x y:ℝ)^2 = (eucl x*eucl y)^2 := by
    rw [sq_abs,wedge_mul,mul_pow,eucl_sq,eucl_sq,pair]
    push_cast
    ring
  nlinarith only [he,sq_nonneg (pair x y:ℝ),mul_nonneg (eucl_nn x) (eucl_nn y),
    abs_nonneg (wedge x y:ℝ)]

namespace Frame

variable (F : Frame)

def act (x : Line) : Line := (x.1*F.r.1+x.2*F.f.1,x.1*F.r.2+x.2*F.f.2)
def len (x : Line) : ℝ := eucl (F.act x)/Real.sqrt F.D
def height (x : Line) := Real.log (F.len x)

lemma on_mark : F.act mark = F.r := by simp [act,mark]

lemma wedge_act (x y : Line) : wedge (F.act x) (F.act y) = F.D*wedge x y := by
  rw [← F.area]
  simp only [wedge,act]
  ring

lemma len_nn (x : Line) : 0 ≤ F.len x := div_nonneg (eucl_nn _) (Real.sqrt_nonneg _)

lemma area_bound (x y : Line) : |(wedge x y:ℝ)| ≤ F.len x * F.len y := by
  have h := wedge_area (F.act x) (F.act y)
  have hp : (0:ℝ) < F.D := by exact_mod_cast F.pos
  rw [F.wedge_act,Int.cast_mul,Int.cast_natCast,abs_mul,abs_of_pos hp] at h
  rw [len,len,div_mul_div_comm,← sq,Real.sq_sqrt hp.le,le_div_iff₀ hp,mul_comm]
  exact h

lemma mark_bound (x : Line) : |(x.2:ℝ)| ≤ F.len mark * F.len x := by
  simpa [wedge,mark] using F.area_bound mark x

lemma mark_pos : 0 < F.len mark := by
  rcases (F.len_nn mark).eq_or_lt with h|h
  · have := F.mark_bound (0,1)
    norm_num [← h] at this
  exact h

lemma len_pos (hy : y.2 ≠ 0) : 0 < F.len y := by
  have h := F.mark_bound y
  exact pos_of_mul_pos_right ((abs_pos.mpr (by exact_mod_cast hy)).trans_le h) F.mark_pos.le

end Frame

lemma same_line {u v : Line} (hu : IsCoprime u.1 u.2) (hv : IsCoprime v.1 v.2)
    (h : wedge u v = 0) : u.2.natAbs = v.2.natAbs := by
  rw [wedge,sub_eq_zero] at h
  apply Nat.dvd_antisymm
  · rw [Int.natAbs_dvd_natAbs]
    exact hu.symm.dvd_of_dvd_mul_left (by rw [h];apply dvd_mul_right)
  rw [Int.natAbs_dvd_natAbs]
  exact hv.symm.dvd_of_dvd_mul_right (by rw [← h];apply dvd_mul_left)

end Rational
end Runner
