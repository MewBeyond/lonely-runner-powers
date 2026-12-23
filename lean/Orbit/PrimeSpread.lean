import Orbit.Coloring
import Orbit.Residues

noncomputable section
open Finset
namespace Runner
/-- Fluctuations of the number of divisors in a chosen set of primes. -/
def invMass (P : Finset ℕ) : ℝ := ∑ p ∈ P, 1/(p:ℝ)
def marks (P : Finset ℕ) (n : ℕ) : ℝ := ∑ p ∈ P, bit (p ∣ n)

variable {P : Finset ℕ} {p q N b : ℕ}

lemma invMass_nn (P : Finset ℕ) : 0 ≤ invMass P := sum_nonneg fun _ _ => by positivity

lemma invMass_unbounded (B : ℝ) : ∃ P, Primes P ∧ B < invMass P := by
  by_contra! h
  apply not_summable_one_div_on_primes
  refine summable_of_sum_le (c:=B) ?_ fun S => ?_
  · intro n
    simp only [Pi.zero_apply,Set.indicator]
    split <;> positivity
  have hu := h (S.filter Nat.Prime) (fun _ hp => (mem_filter.mp hp).2)
  simpa [invMass,sum_filter,Set.indicator] using hu

lemma sum_dvd (hp : 0 < p) (hd : p ∣ N) :
    ∑ n ∈ range N, bit (p ∣ n) = (N:ℝ)/p := by
  simpa only [Nat.modEq_zero_iff_dvd] using sum_residue hp hd 0

lemma sum_both_dvd (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hd : p ∣ N) (hd' : q ∣ N) :
    ∑ n ∈ range N, bit (p ∣ n) * bit (q ∣ n) = (N:ℝ)/(p*q) := by
  have hc := (Nat.coprime_primes hp hq).mpr hne
  have e (n : ℕ) : p ∣ n ∧ q ∣ n ↔ p*q ∣ n :=
    ⟨fun h => hc.mul_dvd_of_dvd_of_dvd h.1 h.2, fun h =>
      ⟨dvd_trans (dvd_mul_right ..) h,dvd_trans (dvd_mul_left ..) h⟩⟩
  simp_rw [← bit_and,e]
  simpa only [Nat.cast_mul] using
    sum_dvd (mul_pos hp.pos hq.pos) (hc.mul_dvd_of_dvd_of_dvd hd hd')

def centeredBit (p n : ℕ) := bit (p ∣ n) - 1/(p:ℝ)

lemma prime_cov (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hd : p ∣ N) (hd' : q ∣ N) :
    ∑ n ∈ range N, centeredBit p n * centeredBit q n = 0 := by
  simp_rw [centeredBit,sub_mul,mul_sub]
  simp only [sum_sub_distrib,← sum_mul,← mul_sum,sum_both_dvd hp hq hne hd hd',
    sum_dvd hp.pos hd,sum_dvd hq.pos hd',sum_const,card_range,nsmul_eq_mul]
  have := hp.pos
  have := hq.pos
  field_simp
  ring

lemma prime_var (hp : p.Prime) (hd : p ∣ N) :
    ∑ n ∈ range N, centeredBit p n * centeredBit p n ≤ (N:ℝ)/p := by
  have e (n : ℕ) : bit (p ∣ n)*bit (p ∣ n) = bit (p ∣ n) := by
    rw [← bit_and,and_self]
  simp_rw [centeredBit,sub_mul,mul_sub,e]
  simp only [sum_sub_distrib,← sum_mul,← mul_sum,sum_dvd hp.pos hd,
    sum_const,card_range,nsmul_eq_mul]
  have := hp.pos
  field_simp
  linarith

lemma mark_spread (hp : Primes P) (hd : ∀ p ∈ P, p ∣ N) :
    ∑ n ∈ range N, (marks P n - invMass P)^2 ≤ N*invMass P := by
  have e (n : ℕ) : marks P n - invMass P = ∑ p ∈ P, centeredBit p n := by
    simp [marks,invMass,centeredBit,sum_sub_distrib]
  simp_rw [e,pow_two,sum_mul_sum]
  rw [sum_comm,invMass,mul_sum]
  refine sum_le_sum fun p h => ?_
  rw [sum_comm,sum_eq_single_of_mem p h]
  · rw [← mul_div_assoc,mul_one]
    exact prime_var (hp p h) (hd p h)
  intro q g hq
  exact prime_cov (hp p h) (hp q g) (Ne.symm hq) (hd p h) (hd q g)

lemma mark_count {S : Finset ℕ} {J : ℝ} (hp : Primes P) (hd : ∀ p ∈ P, p ∣ N)
    (hj : 0 < J) (hu : invMass P ≤ J)
    (hs : S ⊆ range N) (h : ∀ n ∈ S, J/8 ≤ |marks P n - invMass P|) :
    (S.card:ℝ) ≤ 64*N/J := by
  have hb : ∑ _n ∈ S, (J/8)^2 ≤ ∑ n ∈ S, (marks P n - invMass P)^2 := by
    refine sum_le_sum fun n hn => ?_
    simpa only [sq_abs] using pow_le_pow_left₀ (by positivity) (h n hn) 2
  have he := hb.trans ((sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)).trans
    ((mark_spread hp hd).trans (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _))))
  rw [sum_const,nsmul_eq_mul] at he
  rw [le_div_iff₀ hj]
  apply le_of_mul_le_mul_right _ hj
  linarith only [he]

def rich (P : Finset ℕ) (n : ℕ) := 9 * invMass P / 8 ≤ marks P n
def atypical (P : Finset ℕ) (b : ℕ) := marks P b < invMass P / 2
instance (P : Finset ℕ) (n : ℕ) : Decidable (rich P n) := by unfold rich; infer_instance
instance (P : Finset ℕ) (b : ℕ) : Decidable (atypical P b) := by unfold atypical; infer_instance

lemma rich_count (hp : Primes P) (hd : ∀ p ∈ P, p ∣ N) (hj : 0 < invMass P) :
    (((range N).filter (rich P)).card:ℝ) ≤ 64*N/invMass P := by
  refine mark_count hp hd hj le_rfl (filter_subset ..) fun n h => ?_
  apply le_trans _ (le_abs_self _)
  have hn : 9 * invMass P / 8 ≤ marks P n := (mem_filter.mp h).2
  linarith

def spans (V : ℝ) := Icc 1 ⌊V⌋₊

lemma mem_spans {V : ℝ} (hv : 0 ≤ V) : b ∈ spans V ↔ 0 < b ∧ (b:ℝ) ≤ V := by
  rw [spans,mem_Icc,Nat.le_floor_iff hv];rfl

lemma spans_card {V : ℝ} (hv : 0 ≤ V) : ((spans V).card:ℝ) ≤ V := by
  simpa only [spans,Nat.card_Icc,Nat.add_sub_cancel] using Nat.floor_le hv

def cycleLen (P : Finset ℕ) := ∏ p ∈ P, p
lemma cycle_dvd (h : p ∈ P) : p ∣ cycleLen P := dvd_prod_of_mem (fun p => p) h
lemma cycle_pos (hp : Primes P) : 0 < cycleLen P := prod_pos fun _ h => (hp _ h).pos

lemma atypical_count {V : ℝ} (hp : Primes P) (hj : 0 < invMass P) (hv : cycleLen P ≤ V) :
    (((spans V).filter (atypical P)).card:ℝ) ≤ 128*V/invMass P := by
  let L := cycleLen P
  have hl : (0:ℝ) < L := by exact_mod_cast cycle_pos hp
  have h0 := hl.le.trans hv
  let N := (⌊V/L⌋₊+1)*L
  have h1 : V < (N:ℝ) := by
    unfold N
    push_cast
    exact (div_lt_iff₀ hl).mp (Nat.lt_floor_add_one _)
  have h2 : (N:ℝ) ≤ 2*V := by
    have hu := (le_div_iff₀ hl).mp (Nat.floor_le (div_nonneg h0 hl.le))
    unfold N
    push_cast
    change (L:ℝ) ≤ V at hv
    linarith
  have hd : ∀ p ∈ P, p ∣ N := fun _ h => dvd_mul_of_dvd_right (cycle_dvd h) _
  refine le_trans (mark_count hp hd hj le_rfl ?_ ?_) ?_
  · intro b hb
    have e := ((mem_spans h0).mp (mem_filter.mp hb).1).2.trans_lt h1
    exact mem_range.mpr (by exact_mod_cast e)
  · intro b hb
    apply le_trans _ (neg_le_abs _)
    have hu : marks P b < invMass P / 2 := (mem_filter.mp hb).2
    linarith
  exact div_le_div_of_nonneg_right (by linarith) hj.le

end Runner
