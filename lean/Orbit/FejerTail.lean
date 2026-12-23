import Orbit.FejerKernel
import Orbit.Boundary

noncomputable section
open Finset
namespace Runner
namespace Trio
open MeasureTheory

variable {δ C : ℝ} {F E : Signal} {N : ℕ}

lemma inverse_area (h : 0 < δ) (g : δ ≤ 1/2) :
    avg δ (1/2) (fun x => x^(-2:ℤ)) ≤ 1/δ := by
  have ha : (0:ℝ) ∉ Set.uIcc δ (1/2) := by
    rw [Set.uIcc_of_le g];exact fun hu => h.not_ge hu.1
  rw [avg_eq g,integral_zpow (.inr ⟨by norm_num,ha⟩)]
  norm_num
  linarith

lemma tail_area (h : 0 < δ) (g : δ ≤ 1/2) (N : ℕ) :
    avg δ (1/2) (kernel N) ≤ 1/(4*N*δ:ℝ) := by
  have he : ContinuousOn (fun x => x^(-2:ℤ)) (Set.Icc δ (1/2)) :=
    continuousOn_id.zpow₀ _ fun _ hi => .inl (h.trans_le hi.1).ne'
  have hi : Band δ (1/2) (fun x => 1/(4*N:ℝ)*x^(-2:ℤ)) :=
    (continuousOn_const.mul he).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  refine (avg_mono ((kernel_ok N).band _ _) hi (fun _ hx =>
    kernel_point (h.trans hx.1) hx.2.le N)).trans ?_
  rw [avg_scale]
  exact (mul_le_mul_of_nonneg_left (inverse_area h g)
    (show (0:ℝ) ≤ 1/(4*N) by positivity)).trans_eq (by ring)

lemma centered_mean (hp : Function.Periodic F 1) :
    mean F = avg (-(1/2)) (1/2) F := by
  have e := turn_period hp (-(1/2))
  rw [show -(1/2:ℝ) + 1 = 1/2 by norm_num] at e
  exact e

lemma central_mass (h : 0 < δ) (g : δ ≤ 1/2) (N : ℕ) :
    mean (kernel N)-1/(2*N*δ:ℝ) ≤ avg (-δ) δ (kernel N) := by
  have hr : avg (-(1/2)) (-δ) (kernel N) = avg δ (1/2) (kernel N) := by
    rw [avg_eq (neg_le_neg g),avg_eq g,← intervalIntegral.integral_comp_neg]
    simp_rw [kernel_even]
  rw [centered_mean (kernel_per N)]
  have hu := (kernel_ok N).band
  rw [← avg_join (neg_le_neg g) (by linarith) (hu ..) (hu ..),
    ← avg_join (by linarith : -δ ≤ δ) g (hu ..) (hu ..),hr]
  have hv := tail_area h g N
  linear_combination 2*hv

def blur (N : ℕ) (G : Signal) (x : ℝ) := mean (fun u => kernel N (x-u) * G u)

lemma blur_shift (N : ℕ) (G : Signal) (hg : Function.Periodic G 1) (x : ℝ) :
    blur N G x = avg (-(1/2)) (1/2) (fun y => kernel N y * G (x+y)) := by
  have h : Function.Periodic (fun y => kernel N y * G (x+y)) 1 := by
    intro y; dsimp only; rw [kernel_per N,← add_assoc,hg]
  rw [← centered_mean h,blur,mean,mean,← turn_translate h (-x)]
  simp only [add_neg_cancel_left]
  refine congrArg _ (funext fun u => ?_)
  rw [show -x+u = -(x-u) by ring,kernel_even]

lemma blur_lower (hf : Local C F) (he : Layer C δ E) (hc : Changes F E δ)
    (h : 0 < δ) (g : δ ≤ 1/2) (N : ℕ) (x : ℝ) :
    (mean (kernel N)-1/(2*N*δ:ℝ))*F x ≤ blur N (fun u => F u+E u) x := by
  let f := fun y => kernel N y*(F (x+y)+E (x+y))
  have hu : Tame f := (kernel_ok _).mul ((hf.ok.add he.ok).comp
    (u:=fun y => x+y) (by fun_prop))
  have he' (a b) : 0 ≤ avg a b f :=
    integral_nonneg fun y => mul_nonneg (kernel_nn ..) (add_nonneg (hf.nn _) (he.nn _))
  rw [blur_shift N (fun u => F u + E u) (hf.per.add he.per)]
  refine (mul_le_mul_of_nonneg_right (central_mass h g N) (hf.nn x)).trans ?_
  rw [← avg_mul]
  refine le_trans (b:=avg (-δ) δ f) ?_ ?_
  · refine avg_mono (((kernel_ok N).mul (Tame.const _)).band ..) (hu.band ..) fun y hy =>
      mul_le_mul_of_nonneg_left ?_ (kernel_nn ..)
    by_cases e : F (x+y) = F x
    · exact e.ge.trans (le_add_of_nonneg_right (he.nn _))
    exact (hf.le x).trans (le_add_of_nonneg_of_le (hf.nn _) (hc _ x
      (by rw [add_sub_cancel_left];exact (abs_lt.mpr hy).le) e))
  change _ ≤ avg (-(1/2)) (1/2) f
  rw [← avg_join (neg_le_neg g) (by linarith) (hu.band ..) (hu.band ..),
      ← avg_join (by linarith : -δ ≤ δ) g (hu.band ..) (hu.band ..)]
  exact le_add_of_nonneg_of_le (he' ..) (le_add_of_nonneg_right (he' ..))

end Trio
end Runner
