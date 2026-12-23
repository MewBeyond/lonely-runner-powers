import Orbit.FactorTree
import Orbit.LogValues

noncomputable section
open Finset
namespace Runner
namespace Trio

variable {x y z σ : ℝ} {J : ℕ} {I : Finset ℕ}
lemma gain (h : 0<σ) (g : σ ≤ 1) : σ/4 ≤ 1-bp (-σ) := by
  have h1 := Real.log_le_sub_one_of_pos (bp_pos σ)
  rw [log_bp] at h1
  have h2 := bp_mono g
  rw [bp_one] at h2
  rw [bp_neg,le_sub_comm,inv_le_iff_one_le_mul₀ (bp_pos _)]
  nlinarith only [h1,mul_le_mul_of_nonneg_left logTwoLo.le h.le,
    mul_le_mul_of_nonneg_left h2 h.le]

lemma declining (h : 0<σ) (g : σ ≤ 1) (x : ℝ) (N : ℕ) :
    ∑ i ∈ range N, bp (x-σ*i) ≤ 4/σ*bp x := by
  have he (i : ℕ) : bp (x-σ*i) = bp x*bp (-σ)^i := by
    rw [bp_pow,← bp_add,neg_mul,sub_eq_add_neg]
  simp_rw [he,← mul_sum]
  rw [mul_comm (4/σ)]
  refine mul_le_mul_of_nonneg_left ?_ (bp_nn x)
  rw [le_div_iff₀ h]
  have hl := mul_le_mul_of_nonneg_left (gain h g)
    (sum_nonneg (s:=range N) fun i _ => pow_nonneg (bp_nn (-σ)) i)
  rw [geom_sum_mul_neg] at hl
  linarith only [hl,pow_nonneg (bp_nn (-σ)) N]

lemma declining_from (h : 0<σ) (g : σ ≤ 1) (x : ℝ) (hI : ∀ i ∈ I, J ≤ i) :
    ∑ i ∈ I, bp (x-σ*i) ≤ 4/σ*bp (x-σ*J) := by
  refine le_trans ?_ (declining h g (x-σ*J) (I.sup id+1))
  refine charge (fun i => i-J) ?_ ?_ ?_ (fun _ _ => bp_nn _)
  · intro i hi
    have e : i ≤ I.sup id := le_sup (f:=id) hi
    simp only [mem_range];omega
  · intro a ha b hb e
    have := hI a ha
    have := hI b hb
    dsimp only at e
    omega
  intro a ha
  rw [Nat.cast_sub (hI a ha)]
  apply bp_mono; exact le_of_eq (by ring)

lemma growing (h : 1≤σ) (x : ℝ) (J : ℕ) :
    ∑ i ∈ range J, bp (x+σ*i) ≤ bp (x+σ*J) := by
  induction J with
  | zero => rw [sum_range_zero];exact bp_nn _
  | succ n ih =>
    rw [sum_range_succ]
    refine (add_le_add_right ih _).trans ?_
    rw [← two_mul,← bp_one,← bp_add,bp_le,Nat.cast_succ];linarith

lemma below_double (n : ℕ) (hn : 0<n) :
    ∃ j ∈ range (n+1), n ≤ 2^j ∧ 2^j < 2*n := by
  have e : ∃ j : ℕ, n ≤ 2^j := ⟨n,Nat.lt_two_pow_self.le⟩
  refine ⟨Nat.find e,mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.find_min' e Nat.lt_two_pow_self.le)),
    Nat.find_spec e,?_⟩
  by_cases h : Nat.find e = 0
  · rw [h,pow_zero];omega
  have g : (2:ℕ)^(Nat.find e-1)<n :=
    lt_of_not_ge (Nat.find_min e (by omega : Nat.find e-1 < Nat.find e))
  exact (show (2:ℕ)^Nat.find e = 2*2^(Nat.find e-1) by
    rw [← pow_succ',Nat.sub_add_cancel (by omega)]).trans_lt (Nat.mul_lt_mul_of_pos_left g (by decide))

end Trio
end Runner
