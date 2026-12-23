import Orbit.ScalarCosts

noncomputable section
open Finset
namespace Runner
namespace Rational

def gamma : ℝ :=
  sInf (Set.range fun n : ℕ => (harmonic (n+1) : ℝ) - Real.log (↑(n+1:ℕ)))

lemma gamma_nn : 0 ≤ gamma := by
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨n,rfl⟩
  apply sub_nonneg.mpr
  exact le_trans (Real.log_le_log (by positivity)
    (show (↑(n+1:ℕ):ℝ) ≤ ↑(n+1+1:ℕ) by gcongr;omega)) (log_add_one_le_harmonic _)

def arch (a : ℕ) (T : ℝ) :=
  (a:ℝ)^2/2 * (1-1/T) * ((T*Real.log T - (T-1)*Real.log (T-1))/(T-1) -
    gamma - Real.log (2*Real.pi))

def reflection (a : ℕ) (T : ℝ) :=
  -((a:ℝ)^2/4) * avg 1 T (fun z => avg 1 T (fun y => 1 / (z*y*(z+y))))

variable {T : ℝ}

lemma window_entropy (hT : 2 ≤ T) :
    (T*Real.log T - (T-1)*Real.log (T-1))/(T-1) ≤ Real.log (2*Real.pi) := by
  have ht : 0 < T := by linarith
  have hx : 0 < T-1 := by linarith
  have ht' : 0 < (2:ℝ) := by norm_num
  have h₁ := Real.log_le_sub_one_of_pos (show 0 < T/2 by positivity)
  have h₂ := Real.log_le_sub_one_of_pos (show 0 < T/(T-1)/2 by positivity)
  rw [Real.log_div ht.ne' ht'.ne'] at h₁
  rw [Real.log_div (by positivity) ht'.ne',Real.log_div ht.ne' hx.ne'] at h₂
  have e : (T-1)*(T/(T-1)/2-1) = T/2-(T-1) := by field_simp
  have h₂' := mul_le_mul_of_nonneg_left h₂ hx.le
  rw [e] at h₂'
  refine le_trans ?_ (Real.log_le_log (x:=2*2) (by norm_num)
    (mul_le_mul_of_nonneg_left Real.two_le_pi ht'.le))
  rw [Real.log_mul ht'.ne' ht'.ne',div_le_iff₀ hx]
  nlinarith only [h₁,h₂',mul_nonneg (sub_nonneg.mpr hT) (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))]

lemma real_credit (a : ℕ) (hT : 2 ≤ T) : arch a T + reflection a T ≤ 0 := by
  have h : (1:ℝ) ≤ T := by linarith
  have h' : 0 < T := by linarith
  apply add_nonpos
  · exact mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (by positivity) (sub_nonneg.mpr (by rw [div_le_iff₀ h',one_mul];exact h)))
      (by linarith only [window_entropy hT,gamma_nn])
  apply mul_nonpos_of_nonpos_of_nonneg (by simp;positivity)
  apply avg_nn
  intro z hz
  apply avg_nn
  intro y hy
  have : 0 < y := by linarith [hy.1]
  have : 0 < z := by linarith [hz.1]
  positivity

end Rational
end Runner
