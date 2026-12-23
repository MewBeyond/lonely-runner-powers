import Orbit.OStatement

noncomputable section
open Finset
namespace Runner
namespace Twelve

/-- The arguments and the first coefficients of O, Lemma 4.1, may
lie in different fields. Only approximation modulo integral elements
is used from density in the completion. -/
structure Coeff (p : ℕ) where
  A : Place p
  F : Place p
  emb : A.K →+* F.K
  compatible : ∀ x : A.K, x ≠ 0 → F.v (emb x) = A.v x
  dense : ∀ y : F.K, ∃ x : A.K, F.AtLeast 0 (emb x - y)
  d : A.K → F.K
  log_prod : ∀ x y, x ≠ 0 → y ≠ 0 → F.AtLeast 0 (d (x*y) - (d x + d y))
  integral_sum : ∀ x y, A.AtLeast 0 x → A.AtLeast 0 y →
    F.AtLeast 0 (emb (x+y)*d (x+y) - (emb x*d x + emb y*d y))
  at_nat : ∀ n : ℕ, 0 < n → A.v n = ord p n
  nat_log : ∀ n : ℕ, 0 < n → F.AtLeast (if ord p n = 0 then 0 else -1) (d n)
  i : A.K
  ζ : A.K
  i_sq : i^2 = -1
  cube : ζ^3 = 1
  distinct : ζ ≠ 1

namespace Coeff
variable {p : ℕ} (D : Coeff p)

def rep (x : D.A.K) := Classical.choose (D.dense (D.d x))

lemma threshold (x : D.A.K) (b : ℝ) :
    D.F.AtLeast b (D.emb x) ↔ D.A.AtLeast b x := by
  rcases eq_or_ne x 0 with rfl|h
  · simp [Place.AtLeast]
  simp [Place.AtLeast, D.compatible x h]

lemma represents (x : D.A.K) :
    D.F.AtLeast 0 (D.emb (D.rep x)-D.d x) :=
  Classical.choose_spec (D.dense (D.d x))

lemma weighted (x : D.A.K) (hx : D.A.AtLeast 0 x) :
    D.F.AtLeast 0 (D.emb (x*D.rep x)-D.emb x*D.d x) := by
  rw [map_mul,← mul_sub]
  exact (((D.threshold x 0).mpr hx).mul (D.represents x)).relax (by norm_num)

def model : Local p where
  toPlace := D.A
  d := D.rep
  log_prod := by
    intro x y hx hy
    apply (D.threshold _ _).mp
    rw [map_sub,map_add]
    have h := ((D.represents (x*y)).add (D.log_prod x y hx hy)).sub
      ((D.represents x).add (D.represents y))
    convert h using 1
    ring
  integral_sum := by
    intro x y hx hy
    apply (D.threshold _ _).mp
    rw [map_sub,map_add]
    have h := ((D.weighted (x+y) (hx.add hy)).add (D.integral_sum x y hx hy)).sub
      ((D.weighted x hx).add (D.weighted y hy))
    convert h using 1
    ring

def cover : Cover p where
  toLocal := D.model
  i := D.i
  ζ := D.ζ
  i_sq := D.i_sq
  cube := D.cube
  distinct := D.distinct

end Coeff
end Twelve
end Runner
