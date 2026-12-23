import Orbit.PeriodicMean

noncomputable section
open Finset
namespace Runner
namespace Trio

open MeasureTheory
open scoped ComplexConjugate
abbrev ZSignal := ℝ → ℂ
def spin (n : ℤ) : ZSignal := fun x =>
  Complex.exp (n*(2*(Real.pi:ℂ)*Complex.I)*(x:ℂ))

def cmean (f : ZSignal) := ∫ x in Set.Ioo (0:ℝ) 1, f x
abbrev CInt (f : ZSignal) := Integrable f (volume.restrict (Set.Ioo (0:ℝ) 1))

lemma mean_cast (f : Signal) : (mean f:ℂ) = cmean (fun t => f t) :=
  integral_complex_ofReal.symm

lemma cmean_scale (c : ℂ) (f : ZSignal) :
    cmean (fun x => c*f x) = c*cmean f := integral_const_mul ..
lemma cmean_times (c : ℂ) (f : ZSignal) :
    cmean (fun x => f x*c) = cmean f*c := integral_mul_const ..

lemma cmean_sum {ι : Type*} {s : Finset ι} {f : ι → ZSignal} (h : ∀ i ∈ s, CInt (f i)) :
    cmean (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, cmean (f i) := integral_finset_sum s h

lemma spin_cont (n : ℤ) : Continuous (spin n) := by unfold spin;fun_prop
lemma spin_int (n : ℤ) : CInt (spin n) :=
  (spin_cont n).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
lemma spin_norm (n : ℤ) (x : ℝ) : ‖spin n x‖ = 1 := by
  unfold spin
  convert Complex.norm_exp_ofReal_mul_I (n*(2*Real.pi)*x) using 3
  push_cast
  ring

lemma spin_zero (x : ℝ) : spin 0 x = 1 := by simp [spin]
lemma spin_turn (n : ℤ) : spin n 1 = 1 := by
  simpa only [spin,Complex.ofReal_one,mul_one] using Complex.exp_int_mul_two_pi_mul_I n

lemma spin_per (n : ℤ) : Function.Periodic (spin n) 1 := by
  intro x
  simp only [spin,Complex.ofReal_add,mul_add,Complex.exp_add,Complex.ofReal_one,mul_one,
    Complex.exp_int_mul_two_pi_mul_I]

lemma spin_conj (n : ℤ) (x : ℝ) : conj (spin n x) = spin (-n) x := by
  unfold spin
  rw [← Complex.exp_conj]
  congr 1
  simp [map_ofNat]

lemma spin_neg (n : ℤ) (x : ℝ) : spin n (-x) = spin (-n) x := by
  simp [spin]

lemma spin_sub (n : ℤ) (x y : ℝ) : spin n (x-y) = spin n x*spin (-n) y := by
  unfold spin
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma spin_add (n m : ℤ) (x : ℝ) : spin n x * spin m x = spin (n+m) x := by
  unfold spin
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma spin_at (n : ℤ) (i : ℕ) (x : ℝ) : spin n (i*x) = spin (n*i) x := by
  unfold spin
  congr 1
  push_cast
  ring

lemma orthogonal (n : ℤ) : cmean (spin n) = if n=0 then 1 else 0 := by
  by_cases h : n=0
  · subst n
    rw [if_pos rfl,show spin 0 = (fun t => ((fun _ : ℝ => (1:ℝ)) t:ℂ)) by
      funext t;rw [spin_zero,Complex.ofReal_one],← mean_cast,(Reads.const _).at_mean,
      Complex.ofReal_one]
  rw [if_neg h,cmean,← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le zero_le_one]
  unfold spin
  rw [integral_exp_mul_complex (c:=(n:ℂ)*(2*Real.pi*Complex.I))
    (mul_ne_zero (Int.cast_ne_zero.mpr h) (mul_ne_zero
      (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero))]
  simp [Complex.exp_int_mul_two_pi_mul_I]

end Trio
end Runner
