import Orbit.BlurExpansion

noncomputable section
open Finset
namespace Runner
namespace Trio

/-- A real trigonometric polynomial in the clock of speed i. -/
structure Cover (N i : ℕ) where
  x : Signal
  a : ℤ → ℂ
  ok : Tame x
  nn : ∀ t, 0 ≤ x t
  expansion : ∀ t, (x t:ℂ) = harmonicSum N i a t

namespace Cover
variable {N i : ℕ} {F E : Signal} {C δ r : ℝ}

def Bound (P : Cover N i) (f : Signal) (M : ℝ) :=
  (∀ x, f x ≤ P.x x) ∧ ∀ n ∈ band N, ‖P.a n‖ ≤ M

def empty (N i : ℕ) : Cover N i :=
  ⟨fun _ => 0,fun _ => 0,Tame.const _,fun _ => le_rfl,fun _ => by simp [harmonicSum]⟩

instance (N i : ℕ) : Inhabited (Cover N i) := ⟨empty N i⟩

lemma blur_ok {G : Signal} (h : Tame G) (N i : ℕ) (r : ℝ) :
    Tame (fun t => blur N G (i*t) / r) := by
  let f := fun (t u : ℝ) => kernel N (i*t-u)*G u
  have ht : Tame (Function.uncurry f) :=
    ((kernel_ok N).comp (u:=fun p : ℝ × ℝ => i*p.1-p.2) (by fun_prop)).mul
    (h.comp measurable_snd)
  exact (ht.integrate 0 1).div r

lemma exists_bound (hf : Local C F) (hp : 0 < N)
    (h : 0 < δ) (g : δ ≤ 1/2) (hr : 0 < r) (hret : r ≤ 1-1/(2*N*δ:ℝ))
    (i : ℕ) (M : ℝ) (hb : mean F + 4*C*δ ≤ M*r) :
    ∃ P : Cover N i, P.Bound (clock i F) M := by
  obtain ⟨E,he,hy⟩ := hf.layer _ h.le
  let G := fun u => F u+E u
  have hG : Tame G := hf.ok.add he.ok
  have hn (t : ℝ) : 0 ≤ G t := add_nonneg (hf.nn _) (he.nn _)
  have hl (t : ℝ) : clock i F t ≤ blur N G (i*t) / r := by
    rw [le_div_iff₀ hr,mul_comm]
    have hh := blur_lower hf he hy h g N (i*t)
    rw [kernel_mean hp] at hh
    exact (mul_le_mul_of_nonneg_right hret (hf.nn _)).trans hh
  refine ⟨⟨_,_,blur_ok hG N i r,fun t => (hf.nn _).trans (hl t),
    envelope_expansion hG N i r⟩,hl,fun n _ => ?_⟩
  dsimp only
  rw [norm_div,norm_mul,Complex.norm_real r,Real.norm_eq_abs,abs_of_pos hr,div_le_iff₀ hr]
  have h1 : ‖(weight N n:ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (weight_range hp n).1]
    exact (weight_range hp n).2
  refine (mul_le_of_le_one_left (norm_nonneg _) h1).trans ((mode_bound hG hn n).trans ?_)
  have h2 : mean G = mean F+mean E := ((read hf.ok).add (read he.ok)).at_mean
  rw [h2]
  exact (add_le_add_left he.avg _).trans hb

end Cover
end Trio
end Runner
