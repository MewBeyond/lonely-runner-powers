import Orbit.ScaledMark

noncomputable section
open Finset
namespace Runner
namespace Twelve

variable {p : ℕ} {A : Cover p} {t : A.K} {M : Mark A t} {b : ℝ}

lemma Mark.chart (h : A.LogOK b M.u) (hb : three p ≤ b) :
    M.ChartOK (b+three p/2) := by
  have h0 := (three_nn p).trans hb
  obtain ⟨c,hc,h₁,h₂,h₃,h₄,h₅⟩ := M.scaling h h0
  have h₆ := mul_ne_zero hc M.unz
  have hx : A.x c (c*M.u) = c*(1-M.u) := by rw [Cover.x];ring
  have hy : A.y c (c*M.u) = c*(A.ζ-A.ζ^2*M.u) := by rw [Cover.y];ring
  have fx : A.x c (c*M.u) ≠ 0 := hx ▸ mul_ne_zero hc M.flag₁
  have fy : A.y c (c*M.u) ≠ 0 := hy ▸ mul_ne_zero hc M.flag₂
  have gz : A.AtLeast 0 A.ζ := Or.inr A.vz.ge
  have gc : A.AtLeast 0 c := Or.inr h₁
  have gd : A.AtLeast 0 (c*M.u) := Or.inr h₂
  have gz' : A.AtLeast 0 (A.ζ^2) := by simpa [sq] using gz.mul gz
  have gx : 0 ≤ A.v (A.x c (c*M.u)) := (gc.sub gd).of_ne fx
  have gy : 0 ≤ A.v (A.y c (c*M.u)) := by
    exact ((gz.mul gc).sub (gz'.mul gd)).of_ne fy |>.trans' (le_of_eq (add_zero _).symm)
  have sx : A.Smooth b (A.x c (c*M.u)) := h₃.diff h₄ h0 gc gd
  have sz := A.z_reg.raise hb
  have sz' : A.Smooth b (A.ζ^2) := by rw [sq]; exact sz.prod sz h0 gz gz
  have sy : A.Smooth b (A.y c (c*M.u)) :=
    (sz.prod h₃ h0 gz gc).diff (sz'.prod h₄ h0 gz' gd) h0
      ((gz.mul gc).relax (by linarith)) ((gz'.mul gd).relax (by linarith))
  have hg := A.minimum hc h₆ h₅
  refine ⟨c,hc,?_⟩
  dsimp only
  rw [← hx,← hy]
  rcases le_total (A.v (A.y c (c*M.u))) (A.v (A.x c (c*M.u))) with hv|hv
  · rw [min_eq_right hv] at hg
    exact Or.inl ⟨hv,(sx.chart sy h0 fx fy gy hv).raise (by linarith)⟩
  rw [min_eq_left hv] at hg
  exact Or.inr ⟨hv,(sy.chart sx h0 fy fx gx hv).raise (by linarith)⟩

end Twelve
end Runner
