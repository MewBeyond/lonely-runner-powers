import Orbit.ChartRules

noncomputable section
open Finset
namespace Runner
namespace Twelve
variable {p : ℕ}

structure Cover (p : ℕ) extends Local p where
  i : K
  ζ : K
  i_sq : i^2 = -1
  cube : ζ^3 = 1
  distinct : ζ ≠ 1

namespace Cover

variable (A : Cover p)

lemma i_nz : A.i ≠ 0 := by
  intro e;have h := A.i_sq;rw [e] at h;norm_num at h
lemma z_nz : A.ζ ≠ 0 := by
  intro e;have h := A.cube;rw [e] at h;norm_num at h
lemma vi : A.v A.i = 0 := by
  have h := A.pow A.i_nz 2
  rw [A.i_sq,A.neg,A.one] at h
  push_cast at h;linarith
lemma vz : A.v A.ζ = 0 := by
  have h := A.pow A.z_nz 3
  rw [A.cube,A.one] at h
  push_cast at h;linarith
lemma rho : (A.ζ - A.ζ^2)^2 = -3 := by
  have h : A.ζ^2 + A.ζ + 1 = 0 := by
    apply (mul_eq_zero.mp (show (A.ζ-1)*(A.ζ^2+A.ζ+1) = 0 by
      linear_combination A.cube)).resolve_left (sub_ne_zero.mpr A.distinct)
  linear_combination (A.ζ^2-3*A.ζ+3)*h
lemma rho_nz : A.ζ - A.ζ^2 ≠ 0 := by
  intro e;have h := A.rho;rw [e] at h;norm_num at h
lemma vrho : A.v (A.ζ-A.ζ^2) = three p/2 := by
  have h := A.pow A.rho_nz 2
  rw [A.rho,A.neg,A.at_three] at h
  push_cast at h;linarith

lemma i_reg : A.LogOK (two p) A.i := by
  have h : A.LogOK 0 (A.i^2) := by rw [A.i_sq];exact A.minus
  simpa [A.at_two] using h.root le_rfl (by decide) A.i_nz
lemma z_reg : A.Smooth (three p) A.ζ := by
  have h : A.LogOK 0 (A.ζ^3) := by rw [A.cube];exact A.exact_one
  apply (h.root le_rfl (by decide) A.z_nz).smooth
  norm_num [A.vz,A.at_three]
lemma vfour : A.v 4 = 2*two p := by
  have h := A.pow (by norm_num : (2:A.K) ≠ 0) 2
  norm_num [A.at_two] at h;exact h

end Cover

/-- The two coordinate lines cannot be marks (O, Lemma 3.1). -/
structure Mark (A : Cover p) (t : A.K) where
  u : A.K
  unz : u ≠ 0
  flag₁ : 1-u ≠ 0
  flag₂ : A.ζ-A.ζ^2*u ≠ 0
  rule : u^3*(1-t) = A.i*(1+t) ∨ u^3*(1-t) = -(A.i*(1+t))

end Twelve
end Runner
