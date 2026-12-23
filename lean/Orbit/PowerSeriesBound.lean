import Orbit.Base

noncomputable section
open Finset
namespace Runner
variable {x r : ℝ}

lemma power_step (hr : r ≤ 0) (hr' : r ≠ -1) (hx : 0 < x) :
    (x+1)^r ≤ ((x+1)^(r+1)-x^(r+1))/(r+1) := by
  have he : x ≤ x+1 := by linarith
  have hh : 0 ∉ Set.uIcc x (x+1) := by
    rw [Set.uIcc_of_le he];exact fun h => hx.not_ge h.1
  have hf : ContinuousOn (fun v : ℝ => v^r) (Set.uIcc x (x+1)) :=
    fun v hv => (Real.continuousAt_rpow_const v r
      (Or.inl fun e => hh (e ▸ hv))).continuousWithinAt
  have hm := intervalIntegral.integral_mono_on (μ:=MeasureTheory.volume) he
    (intervalIntegrable_const (c:=(x+1)^r)) hf.intervalIntegrable
    (fun v hv => Real.rpow_le_rpow_of_nonpos (hx.trans_le hv.1) hv.2 hr)
  rw [intervalIntegral.integral_const,add_sub_cancel_left,one_smul,
    integral_rpow (Or.inr ⟨hr',hh⟩)] at hm
  exact hm

lemma power_sum (hr : r ≤ 0) (hr' : r ≠ -1) (n : ℕ) (hn : 0 < n) :
    ∑ i ∈ Icc 1 n, (i:ℝ)^r ≤ 1+((n:ℝ)^(r+1)-1)/(r+1) := by
  induction n,hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [sum_Icc_succ_top (by omega),Nat.cast_add_one]
    refine (add_le_add ih (power_step hr hr' (by exact_mod_cast (show 0<n from hn)))).trans_eq ?_
    ring

lemma fifth_sum (n : ℕ) :
    ∑ i ∈ Icc 1 n, (i:ℝ)^(-(5/4):ℝ) ≤ 5 := by
  rcases eq_zero_or_pos n with rfl|hn
  · simp
  refine le_trans (power_sum (by norm_num) (by norm_num) n hn) ?_
  norm_num
  linarith only [Real.rpow_nonneg (Nat.cast_nonneg n) (-(1/4):ℝ)]

lemma power_sum_short (hr : 0 < r) (hs : r ≤ 1) (n : ℕ) :
    ∑ i ∈ Icc 1 n, (i:ℝ)^(r-1) ≤ (n:ℝ)^r/r := by
  rcases eq_zero_or_pos n with rfl|hn
  · simp [Real.zero_rpow hr.ne']
  refine le_trans (power_sum (by linarith) (by linarith) n hn) ?_
  rw [sub_add_cancel,sub_div]
  linarith only [(le_div_iff₀ hr).mpr (show 1*r ≤ 1 by linarith)]

end Runner
