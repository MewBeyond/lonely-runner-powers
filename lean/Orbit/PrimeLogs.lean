import Orbit.FrequencySlots

noncomputable section
open Finset
namespace Runner
namespace Rational

def powers (n p : ℕ) : ℝ := n.factorization p * Real.log p

lemma powers_nn (n p : ℕ) : 0 ≤ powers n p := by
  rcases eq_or_ne p 0 with rfl|hp
  · simp [powers]
  exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hp))

lemma prime_log_sum {n : ℕ} (hn : 0 < n) :
    ∑ p ∈ n.primeFactors, powers n p = Real.log n := by
  have he : (∏ p ∈ n.primeFactors, (p:ℝ) ^ n.factorization p) = (n:ℝ) := by
    have := Nat.factorization_prod_pow_eq_self hn.ne'
    rw [Finsupp.prod,Nat.support_factorization] at this
    exact_mod_cast this
  have hp (p : ℕ) (h : p ∈ n.primeFactors) : (p:ℝ)^n.factorization p ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast (Nat.prime_of_mem_primeFactors h).ne_zero)
  simpa only [he,Real.log_pow,powers] using
    (Real.log_prod n.primeFactors (fun p => (p:ℝ)^n.factorization p) hp).symm

lemma prime_log_le {n : ℕ} (hn : 0 < n) (I : Finset ℕ) :
    ∑ p ∈ I, powers n p ≤ Real.log n := by
  rw [← prime_log_sum hn]
  have h : ∑ p ∈ I ∪ n.primeFactors, powers n p = ∑ p ∈ n.primeFactors, powers n p := by
    symm
    refine sum_subset subset_union_right fun p _ hh => ?_
    rw [← Nat.support_factorization,Finsupp.notMem_support_iff] at hh
    simp [powers,hh]
  rw [← h]
  exact sum_le_sum_of_subset_of_nonneg subset_union_left fun p _ _ => powers_nn n p

lemma charge_le {n : ℕ} (hn : 0 < n) {I : Finset ℕ} {m : ℕ → ℕ}
    (hp : ∀ p ∈ I, Nat.Prime p)
    (hd : ∀ p ∈ I, p^(m p) ∣ n) :
    ∑ p ∈ I, (m p : ℝ)*Real.log p ≤ Real.log n := by
  refine le_trans (sum_le_sum ?_) (prime_log_le hn I)
  intro p h
  exact mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (((hp p h).pow_dvd_iff_le_factorization hn.ne').mp (hd p h)))
    (Real.log_nonneg (by exact_mod_cast (hp p h).pos))

end Rational
end Runner
