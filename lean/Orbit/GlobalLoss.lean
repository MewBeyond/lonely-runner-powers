import Orbit.OStatement

/-! Sum local losses using the rational product formula. The two small
primes are included in the support even if their orders vanish. -/

noncomputable section
open Finset
namespace Runner
namespace Twelve
open Rational

variable {A B C n : ℕ}

lemma on_support {n : ℕ} (hn : 0 < n) {I : Finset ℕ} (hs : n.primeFactors ⊆ I) :
    ∑ p ∈ I, powers n p = Real.log n := by
  rw [← prime_log_sum hn]
  symm
  refine sum_subset hs fun p _ hp => ?_
  change (ord p n:ℝ)*Real.log p=0
  rw [ord_of_not_mem hp,Nat.cast_zero,zero_mul]

lemma total_extra (A B C : ℕ) :
    ∑ p ∈ Inputs A B C, extras p*Real.log p = 2/3*Real.log 2+23/36*Real.log 3 := by
  have e (p : ℕ) : extras p*Real.log p =
      (if p=2 then 2/3*Real.log 2 else 0) + (if p=3 then 23/36*Real.log 3 else 0) := by
    unfold extras two three
    split_ifs with h h₁ <;> subst_vars <;> norm_num at *
  simp_rw [e,sum_add_distrib]
  simp [Inputs]

def overflow (n : ℕ) (I : Finset ℕ) :=
  ∑ p ∈ I, (defect (ord p n):ℝ)*Real.log p

theorem fibre_estimate (hO : O) (h : SumData A B C) :
    (7187/300000)*Real.log A <
      7187/300000*(90*Real.log 2)+3/8*overflow (A*(B*C)) (Inputs A B C) := by
  obtain ⟨Z,g,hz,hg,hc⟩ := hO A B C h
  have hk := sum_le_sum (s:=Inputs A B C) (fun p hp =>
    mul_le_mul_of_nonneg_right (h.local_bound p (hg p hp)) (Real.log_natCast_nonneg p))
  have hs : A.primeFactors ⊆ Inputs A B C := by
    unfold Inputs
    rw [Nat.primeFactors_mul h.pa.ne' (Nat.mul_pos h.pb h.pc).ne']
    intro p hp
    exact mem_insert_of_mem (mem_insert_of_mem (mem_union_left _ hp))
  have ha : ∑ p ∈ Inputs A B C, (ord p A:ℝ)*Real.log p = Real.log A :=
    on_support h.pa hs
  simp only [sub_mul,add_mul,mul_assoc,sum_sub_distrib,sum_add_distrib,
    ← mul_sum,ha,total_extra] at hk
  unfold G at hk
  unfold overflow
  linarith only [hc,hk,arch_combined h.pa h.equation hz]

end Twelve
end Runner
