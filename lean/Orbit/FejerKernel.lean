import Orbit.TurnCharacters

noncomputable section
open Finset
namespace Runner
namespace Trio
open scoped ComplexConjugate

def series (N : ℕ) (x : ℝ) := ∑ a ∈ range N, spin a x
def kernel (N : ℕ) : Signal := fun x => ‖series N x‖^2/N

lemma series_bound (N : ℕ) (x : ℝ) : ‖series N x‖ ≤ N := by
  refine (norm_sum_le _ _).trans ?_
  simp [spin_norm]
lemma kernel_nn (N : ℕ) (x : ℝ) : 0 ≤ kernel N x := by unfold kernel;positivity
lemma kernel_ok (N : ℕ) : Tame (kernel N) := by
  refine ⟨?_,(N:ℝ)^2/N,fun x => ?_⟩
  · have h : Continuous (series N) :=
      continuous_finset_sum _ (fun i _ => spin_cont i)
    exact (h.norm.pow 2 |>.div_const _).measurable
  rw [abs_of_nonneg (kernel_nn ..)]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (series_bound N x) 2)
    (by positivity)

lemma kernel_per (N : ℕ) : Function.Periodic (kernel N) 1 := by
  intro x
  have h : series N (x+1) = series N x := sum_congr rfl fun _ _ => spin_per _ _
  rw [kernel,kernel,h]
lemma kernel_even (N : ℕ) (x : ℝ) : kernel N (-x) = kernel N x := by
  have h : series N (-x) = conj (series N x) := by
    simp only [series,map_sum,spin_neg,spin_conj]
  rw [kernel,kernel,h,RCLike.norm_conj]

lemma spin_chord (x : ℝ) : ‖spin 1 x - 1‖ = 2*|Real.sin (Real.pi*x)| := by
  let z := ((Real.pi*x:ℝ):ℂ)
  have e : Complex.exp (z*Complex.I) * (2*Complex.I*(Real.sin (Real.pi*x):ℂ)) =
      spin 1 x-1 := by
    rw [Complex.ofReal_sin,Complex.sin]
    change Complex.exp (z*Complex.I) *
      (2*Complex.I*((Complex.exp (-z*Complex.I)-Complex.exp (z*Complex.I))*Complex.I/2)) = _
    calc
      _ = Complex.exp (z*Complex.I)*Complex.exp (z*Complex.I) -
          Complex.exp (z*Complex.I)*Complex.exp (-z*Complex.I) := by
            linear_combination (Complex.exp (z*Complex.I) *
              (Complex.exp (-z*Complex.I) - Complex.exp (z*Complex.I))) * Complex.I_sq
      _ = _ := by
        rw [← Complex.exp_add,← Complex.exp_add,neg_mul,add_neg_cancel,Complex.exp_zero,spin]
        congr 2
        unfold z
        push_cast
        ring
  rw [← e,norm_mul,norm_mul,norm_mul,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs]
  unfold z
  rw [Complex.norm_exp_ofReal_mul_I]
  norm_num

lemma spin_chord_lower {x : ℝ} (h : 0 ≤ x) (g : x ≤ 1/2) : 4*x ≤ ‖spin 1 x - 1‖ := by
  rw [spin_chord]
  have hu := Real.mul_le_sin (mul_nonneg Real.pi_pos.le h)
    (by linarith [mul_le_mul_of_nonneg_left g Real.pi_pos.le] :
      Real.pi*x ≤ Real.pi/2)
  have hv : 2/Real.pi*(Real.pi*x) = 2*x := by have := Real.pi_pos;field_simp
  linarith only [hu,hv,le_abs_self (Real.sin (Real.pi*x))]

lemma series_geo (N : ℕ) (x : ℝ) : ‖series N x‖ * ‖spin 1 x-1‖ ≤ 2 := by
  have h (n : ℕ) : spin n x = (spin 1 x)^n := by
    rw [spin,spin,← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [← norm_mul,series]
  simp_rw [h]
  rw [geom_sum_mul]
  refine (norm_sub_le ..).trans ?_
  rw [norm_pow,spin_norm,norm_one,one_pow];norm_num

lemma kernel_point {x : ℝ} (h : 0 < x) (g : x ≤ 1/2) (N : ℕ) :
    kernel N x ≤ 1/(4*N:ℝ)*x^(-2:ℤ) := by
  have hu := (mul_le_mul_of_nonneg_left (spin_chord_lower h.le g) (norm_nonneg (series N x))).trans
    (series_geo N x)
  have hv : ‖series N x‖ ≤ 1/(2*x) := by
    apply (le_div_iff₀ (by positivity)).mpr
    linarith only [hu]
  refine (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hv 2)
    (Nat.cast_nonneg N : (0:ℝ) ≤ N)).trans_eq ?_
  rw [zpow_neg,zpow_two]
  ring

end Trio
end Runner
