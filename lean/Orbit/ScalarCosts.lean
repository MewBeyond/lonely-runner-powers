import Orbit.PrimeLogs

noncomputable section
open Finset
namespace Runner
namespace Rational

def scalar (p a : ℕ) (T : ℝ) : ℝ :=
  a^2/2*Real.log p * ∑ i ∈ Ico 1 (⌊T⌋₊+1), max (1/(p:ℝ)^i - 1/T) 0

variable {p a : ℕ} {T : ℝ}

lemma floor_credit (hp : 0 < p) (hT : 2 ≤ T) (i : ℕ) :
    T*max (1/(p:ℝ)^i - 1/T) 0 ≤ ((⌊T⌋₊ / p^i:ℕ):ℝ) := by
  have ht : 0 < T := by linarith
  have hq : (0:ℝ) < (p:ℝ)^i := by positivity
  have he : T < (p:ℝ)^i * (((⌊T⌋₊ / p^i:ℕ):ℝ)+1) := by
    apply (Nat.floor_lt ht.le).mp
      (Nat.lt_mul_div_succ ⌊T⌋₊ (show 0 < p^i by positivity)) |>.trans_le
    push_cast
    exact le_rfl
  rw [mul_max_of_nonneg _ _ ht.le,mul_zero,max_le_iff]
  refine ⟨?_,by positivity⟩
  rw [mul_sub,mul_one_div,mul_one_div,div_self ht.ne',sub_le_iff_le_add,
      div_le_iff₀ hq,mul_comm]
  exact he.le

lemma local_scalar (hp : Nat.Prime p) (hT : 2 ≤ T) :
    T*scalar p a T ≤ (a:ℝ)^2/2 * powers ⌊T⌋₊.factorial p := by
  have hn : 1 ≤ ⌊T⌋₊ := Nat.le_floor (by push_cast; linarith)
  rw [scalar,mul_left_comm T,mul_sum,powers,
    Nat.factorization_factorial hp (lt_trans (Nat.log_lt_self p (show 0 < ⌊T⌋₊ from hn).ne') (Nat.lt_succ_self _)),
    Nat.cast_sum, mul_comm (∑ _i ∈ _, _) (Real.log p),← mul_assoc]
  apply mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => floor_credit hp.pos hT i)
  exact mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast hp.pos))

lemma log_fact (hT : 2 ≤ T) : Real.log ⌊T⌋₊.factorial ≤ T * Real.log T := by
  have hn : 1 ≤ ⌊T⌋₊ := Nat.le_floor (by push_cast;linarith)
  have he : (⌊T⌋₊.factorial:ℝ) ≤ (⌊T⌋₊:ℝ)^⌊T⌋₊ := by
    exact_mod_cast Nat.factorial_le_pow ⌊T⌋₊
  have h : (1:ℝ) ≤ ⌊T⌋₊ := by exact_mod_cast hn
  refine le_trans (Real.log_le_log (by exact_mod_cast Nat.factorial_pos _) he) ?_
  rw [Real.log_pow]
  have hh := Nat.floor_le (by linarith : 0 ≤ T)
  exact mul_le_mul hh (Real.log_le_log (by linarith) hh)
    (Real.log_nonneg h) (by linarith)

lemma total_scalar (hT : 2 ≤ T) {I : Finset ℕ} (hp : ∀ p ∈ I, Nat.Prime p) :
    ∑ p ∈ I, scalar p a T ≤ (a:ℝ)^2/2 * Real.log T := by
  apply le_of_mul_le_mul_left _ (by linarith : 0 < T)
  rw [mul_sum,mul_left_comm T ((a:ℝ)^2/2)]
  refine le_trans (sum_le_sum fun p h => local_scalar (hp p h) hT) ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left ((prime_log_le (Nat.factorial_pos _) _).trans
    (log_fact hT)) (by positivity)

end Rational
end Runner
