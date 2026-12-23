import Orbit.SixFlags

noncomputable section
open Finset
namespace Runner
namespace Twelve
variable {p : ℕ} {A : Cover p} {t : A.K}

namespace Mark
variable (M : Mark A t)

/-- The chart uses an entry of smaller valuation as denominator. -/
def ChartOK (b : ℝ) :=
  ∃ c : A.K, c ≠ 0 ∧
    let x := c*(1-M.u)
    let y := c*(A.ζ-A.ζ^2*M.u)
    (A.v y ≤ A.v x ∧ A.Smooth b (x/y)) ∨ (A.v x ≤ A.v y ∧ A.Smooth b (y/x))

variable {M} {b : ℝ}

lemma scaling (h : A.LogOK b M.u) (hb : 0 ≤ b) :
    ∃ c : A.K, c ≠ 0 ∧ 0 ≤ A.v c ∧ 0 ≤ A.v (c*M.u) ∧
      A.Smooth b c ∧ A.Smooth b (c*M.u) ∧ (A.v c = 0 ∨ A.v (c*M.u) = 0) := by
  have hs : A.Smooth b 1 := A.exact_one.smooth (by rw [A.one];linarith)
  rcases le_total 0 (A.v M.u) with h₁|h₁
  · refine ⟨1,one_ne_zero,A.one.ge,?_⟩
    rw [one_mul]
    exact ⟨h₁,hs,h.smooth (by linarith),Or.inl A.one⟩
  have he : A.v (1/M.u) = -A.v M.u := by rw [Local.value_div _ one_ne_zero M.unz,A.one,zero_sub]
  have g := div_ne_zero one_ne_zero M.unz
  refine ⟨1/M.u,g,by linarith,?_⟩
  have hg : A.LogOK b (1/M.u*M.u) := by
    rw [div_mul_cancel₀ _ M.unz];exact A.exact_one.raise hb
  rw [div_mul_cancel₀ _ M.unz]
  exact ⟨A.one.ge,(hg.factor h hb g M.unz).smooth (by linarith),hs,Or.inr A.one⟩

end Mark

namespace Cover
variable (A : Cover p)

def x (c d : A.K) := c-d
def y (c d : A.K) := A.ζ*c-A.ζ^2*d

lemma adj₁ (c d : A.K) : A.y c d-A.ζ^2*A.x c d=(A.ζ-A.ζ^2)*c := by
  unfold x y;ring
lemma adj₂ (c d : A.K) : A.y c d-A.ζ*A.x c d=(A.ζ-A.ζ^2)*d := by
  unfold x y;ring

lemma minimum {c d : A.K} (hc : c ≠ 0) (hd : d ≠ 0)
    (h : A.v c = 0 ∨ A.v d = 0) :
    min (A.v (A.x c d)) (A.v (A.y c d)) ≤ three p / 2 := by
  let r := min (A.v (A.x c d)) (A.v (A.y c d))
  have hx : A.AtLeast r (A.x c d) := Or.inr (min_le_left ..)
  have hy : A.AtLeast r (A.y c d) := Or.inr (min_le_right ..)
  have hz : A.AtLeast 0 A.ζ := Or.inr A.vz.ge
  rcases h with h|h
  · have hh := hy.sub (((hz.mul hz).mul hx).relax (by linarith))
    rw [← sq,A.adj₁] at hh
    have g := hh.of_ne (mul_ne_zero A.rho_nz hc)
    rwa [A.times _ _ A.rho_nz hc,h,A.vrho,add_zero] at g
  have hh := hy.sub ((hz.mul hx).relax (by linarith))
  rw [A.adj₂] at hh
  have g := hh.of_ne (mul_ne_zero A.rho_nz hd)
  rwa [A.times _ _ A.rho_nz hd,h,A.vrho,add_zero] at g

end Cover
end Twelve
end Runner
