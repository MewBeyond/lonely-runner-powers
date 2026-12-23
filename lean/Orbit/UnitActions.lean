import Orbit.PrimeTypical

noncomputable section
open Finset
namespace Runner
/-- Multipliers in the principal congruence subgroup. -/
def rotor (D n : ℕ) := 1 + D*n
def actions (D d : ℕ) := (range d).filter (fun n => d.Coprime (rotor D n))

variable {p q d m n r D : ℕ} {P : Finset ℕ}

lemma rotor_mod (h : m ≡ n [MOD d]) (D : ℕ) : rotor D m ≡ rotor D n [MOD d] :=
  (h.mul_left _).add_left _

lemma rotor_cop (D n : ℕ) : D.Coprime (rotor D n) := by
  refine Nat.coprime_of_dvd fun p hp e g => hp.not_dvd_one ?_
  unfold rotor at g
  exact (Nat.dvd_add_left (dvd_mul_of_dvd_left e n)).mp g

lemma sum_mult_index {A : Type*} [AddCommGroup A] (f : ℕ → A) (d : ℕ)
    (h : ∀ i j, i ≡ j [MOD d] → f i = f j)
    (hc : d.Coprime m) : ∑ n ∈ range d, f (m*n) = ∑ n ∈ range d, f n := by
  by_cases hd : d = 0
  · simp [hd]
  let u := fun i => m*i % d
  have hs : Set.MapsTo u ↑(range d) ↑(range d) := by
    intro i _
    exact mem_range.mpr (Nat.mod_lt _ (Nat.pos_of_ne_zero hd))
  have hi : Set.InjOn u ↑(range d) := by
    intro i hi j hj g
    apply Nat.ModEq.eq_of_lt_of_lt _ (mem_range.mp hi) (mem_range.mp hj)
    apply Nat.ModEq.cancel_right_of_coprime hc
    rw [mul_comm i,mul_comm j]
    exact g
  have he : (range d).image u = range d := eq_of_subset_of_card_le
    (image_subset_iff.mpr hs) (card_image_of_injOn hi).ge
  calc
    _ = ∑ i ∈ range d, f (u i) := by
      exact sum_congr rfl fun i _ => h _ _ (Nat.mod_modEq ..).symm
    _ = _ := by rw [← sum_image hi,he]

lemma sum_shift_index {A : Type*} [AddCommGroup A] (f : ℕ → A) (d : ℕ)
    (h : ∀ i j, i ≡ j [MOD d] → f i = f j) (m : ℕ) :
    ∑ n ∈ range d, f (m+n) = ∑ n ∈ range d, f n := by
  have hs := sum_range_add f m d
  rw [add_comm] at hs
  rw [sum_range_add f d m] at hs
  have e (i : ℕ) : f (d+i) = f i := h _ _ (by simp [Nat.ModEq])
  simp_rw [e] at hs
  exact add_left_cancel ((add_comm ..).trans hs).symm

lemma cop_congr (h : m ≡ n [MOD d]) : d.Coprime m ↔ d.Coprime n := by
  rw [← not_iff_not,Nat.Prime.not_coprime_iff_dvd,Nat.Prime.not_coprime_iff_dvd]
  exact exists_congr fun p => and_congr_right fun _ => and_congr_right fun hp => h.dvd_iff hp

lemma good_shift (hd : 0 < d) (D : ℕ) :
    ∃ t, ∀ n, shun d.primeFactors n → d.Coprime (rotor D (t+n)) := by
  let P := residual d.primeFactors D
  have hp : Primes P := fun _ h => Nat.prime_of_mem_primeFactors (mem_filter.mp h).1
  have hc : (cycleLen P).Coprime D :=
    Nat.coprime_prod_left_iff.mpr fun p h => (hp p h).coprime_iff_not_dvd.mpr (mem_filter.mp h).2
  obtain ⟨t,ht,-⟩ := residue_exists (cycle_pos hp) hc 1
  have h : cycleLen P ∣ rotor D t := by
    unfold rotor
    unfold meets at ht
    exact_mod_cast ht
  refine ⟨t,fun n hn => Nat.coprime_of_dvd fun p pp e g => ?_⟩
  have h1 := Nat.mem_primeFactors.mpr ⟨pp,e,hd.ne'⟩
  have h2 : ¬ p ∣ D := by
    intro h0
    exact (pp.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left h0 (rotor_cop ..))) g
  have h3 : p ∈ P := mem_filter.mpr ⟨h1,h2⟩
  have h4 : p ∣ rotor D t := dvd_trans (cycle_dvd h3) h
  rw [show rotor D (t+n) = rotor D t+D*n by unfold rotor;ring] at g
  exact hn p h1 ((pp.coprime_iff_not_dvd.mpr h2).dvd_of_dvd_mul_left
    ((Nat.dvd_add_right h4).mp g))

def tauDiv (n : ℕ) : ℝ := n.divisors.card

lemma propn_tau (hd : 0 < d) : 1 ≤ tauDiv d * propn d.primeFactors := by
  unfold propn tauDiv
  rw [Nat.card_divisors hd.ne', Nat.cast_prod,← prod_mul_distrib]
  nth_rw 1 [← prod_const_one (s:=d.primeFactors)]
  refine prod_le_prod (fun _ _ => zero_le_one) ?_
  intro p h
  have h0 := Nat.prime_of_mem_primeFactors h
  have hp : (2:ℝ) ≤ p := by exact_mod_cast h0.two_le
  have hf : (2:ℝ) ≤ ↑(d.factorization p + 1) := by
    have hn : 0 < d.factorization p := ord_prime_mem.mpr h
    exact_mod_cast (show 2 ≤ d.factorization p + 1 by omega)
  have hu : 1/2 ≤ 1-1/(p:ℝ) := by linarith [one_div_le_one_div_of_le (by norm_num) hp]
  linarith only [mul_le_mul hf hu (by norm_num) (by positivity)]

lemma tauDiv_pos (hd : 0 < d) : 0 < tauDiv d := by
  unfold tauDiv
  exact_mod_cast (show 0 < (d.divisors).card from card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr hd.ne'⟩)

lemma actions_large (hd : 0 < d) (D : ℕ) : (d:ℝ) ≤ tauDiv d * (actions D d).card := by
  obtain ⟨t,ht⟩ := good_shift hd D
  have hu := shun_count (P:=d.primeFactors) (v:=d) (fun _ h => Nat.prime_of_mem_primeFactors h)
    (fun _ h => Nat.dvd_of_mem_primeFactors h) Nat.one_pos (one_dvd d)
    (fun _ h => (Nat.prime_of_mem_primeFactors h).not_dvd_one) 0
  have he (n : ℕ) : bit (n ≡ 0 [MOD 1]) = 1 := bit_on (Nat.modEq_zero_iff_dvd.mpr (one_dvd _))
  simp_rw [he,mul_one,Nat.cast_one,div_one] at hu
  have h1 : (d:ℝ)*propn d.primeFactors ≤ (actions D d).card := by
    unfold actions
    rw [← sum_bit,← sum_shift_index _ _ (fun i j h => congrArg bit (propext
      (cop_congr (rotor_mod h D)))) t,← hu]
    refine sum_le_sum fun n _ => ?_
    by_cases e : shun d.primeFactors n
    · rw [bit_on e,bit_on (ht n e)]
    rw [bit_off e]
    exact bit_nn _
  exact (show (d:ℝ) ≤ tauDiv d * (d * propn d.primeFactors) by
    linarith only [mul_le_mul_of_nonneg_left (propn_tau hd) (Nat.cast_nonneg (α:=ℝ) d)]).trans
    (mul_le_mul_of_nonneg_left h1 (tauDiv_pos hd).le)
end Runner
