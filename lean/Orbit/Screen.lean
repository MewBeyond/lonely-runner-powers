import Orbit.ThinWave

noncomputable section
open Finset
namespace Runner

variable {d D q j : ℕ} {P : Finset ℕ}

lemma screened_block (h0 : 0 < d) (hj : d.Coprime j) (hD : 0 < D)
    (Z : ℕ) (hp : P ⊆ d.primeFactors) (hd : q ∣ d) (hq : shun P q) :
    ‖∑ n ∈ range d, (if q ∣ rotor D n then
      (bit (shun P (rotor D n)):ℂ) * waves d (rotor D n*j) Z else 0)‖ ≤
      (2:ℝ)^P.card * (D*Z) := by
  induction P using Finset.induction_on generalizing q with
  | empty =>
    have e (n : ℕ) : bit (shun ∅ n) = 1 := bit_on (by simp [shun])
    simpa only [e,Complex.ofReal_one,one_mul,card_empty,pow_zero] using waves_block h0 hd hj hD Z
  | @insert p P hn ih =>
    have hm : P ⊆ d.primeFactors := (subset_insert ..).trans hp
    have h1 := Nat.mem_primeFactors.mp (hp (mem_insert_self ..))
    have hc := h1.1.coprime_iff_not_dvd.mpr (hq p (mem_insert_self ..))
    have a := ih hm hd (fun _ g => hq _ (mem_insert_of_mem g))
    have hv : shun P (p*q) := by
      intro r hr
      have h2 := Nat.prime_of_mem_primeFactors (hm hr)
      rw [h2.dvd_mul]
      exact not_or.mpr ⟨fun g => hn ((Nat.prime_dvd_prime_iff_eq h2 h1.1).mp g ▸ hr),
        hq _ (mem_insert_of_mem hr)⟩
    have b := ih hm (hc.mul_dvd_of_dvd_of_dvd h1.2.1 hd) hv
    have eq (x : ℕ) (w : ℂ) :
        (if q ∣ x then (bit (shun (insert p P) x):ℂ)*w else 0) =
        (if q ∣ x then (bit (shun P x):ℂ)*w else 0) -
        (if p*q ∣ x then (bit (shun P x):ℂ)*w else 0) := by
      have e : shun (insert p P) x ↔ ¬p ∣ x ∧ shun P x := by simp [shun]
      have f : p*q ∣ x ↔ p ∣ x ∧ q ∣ x := ⟨fun h =>
        ⟨dvd_trans (dvd_mul_right ..) h,dvd_trans (dvd_mul_left ..) h⟩,
        fun h => hc.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
      rw [e,bit_and,bit_neg]
      by_cases h : q ∣ x <;> by_cases g : p ∣ x <;> simp [f,h,g,bit]
    simp_rw [eq]
    rw [sum_sub_distrib,card_insert_of_notMem hn,pow_succ]
    exact (norm_sub_le ..).trans (by linarith only [a,b])

lemma two_pow_le_tau (h0 : 0 < d) : (2:ℝ)^d.primeFactors.card ≤ tauDiv d := by
  unfold tauDiv
  rw [Nat.card_divisors h0.ne',Nat.cast_prod,← prod_const]
  refine prod_le_prod (by intros;norm_num) fun p h => ?_
  have he : 0 < d.factorization p := ord_prime_mem.mpr h
  exact_mod_cast (show 2 ≤ d.factorization p + 1 by omega)

lemma rotor_bound (hd : 1 < d) (hj : d.Coprime j) (hD : 0 < D) (Z : ℕ) :
    ‖∑ n ∈ actions D d, waves d (rotor D n*j) Z‖ ≤
      tauDiv d * (D:ℝ)*min (Z:ℝ) d := by
  have he (n : ℕ) : shun d.primeFactors n ↔ d.Coprime n := by
    exact ⟨fun h => Nat.coprime_of_dvd fun p hp e => h p
        (Nat.mem_primeFactors.mpr ⟨hp,e,by omega⟩),fun h p g =>
      (Nat.prime_of_mem_primeFactors g).coprime_iff_not_dvd.mp
        (Nat.Coprime.of_dvd_left (Nat.dvd_of_mem_primeFactors g) h)⟩
  have h0 : 0 < d := by omega
  have h := screened_block h0 hj hD (Z%d) (Subset.refl d.primeFactors)
    (one_dvd d) (fun _ g => (Nat.prime_of_mem_primeFactors g).not_dvd_one)
  have e (n : ℕ) : (bit (shun d.primeFactors (rotor D n)):ℂ) *
      waves d (rotor D n*j) (Z%d) =
      if d.Coprime (rotor D n) then waves d (rotor D n*j) Z else 0 := by
    by_cases hn : d.Coprime (rotor D n)
    · have g : ¬ d ∣ rotor D n*j := fun h' =>
        (Nat.not_dvd_of_pos_of_lt Nat.one_pos hd) ((hn.mul_right hj).dvd_of_dvd_mul_left
          (by simpa using h'))
      rw [bit_on ((he _).mpr hn),Complex.ofReal_one,one_mul,if_pos hn,waves_cancel h0 g Z]
    rw [bit_off (mt (he _).mp hn),Complex.ofReal_zero,zero_mul,if_neg hn]
  simp_rw [if_pos (one_dvd _),e] at h
  rw [actions,sum_filter]
  refine h.trans ?_
  rw [mul_assoc]
  have hf : ((Z%d:ℕ):ℝ) ≤ min (Z:ℝ) d :=
    le_min (Nat.cast_le.mpr (Nat.mod_le ..)) (Nat.cast_le.mpr (Nat.mod_lt _ h0).le)
  exact mul_le_mul (two_pow_le_tau h0) (mul_le_mul_of_nonneg_left hf (by positivity))
    (by positivity) (tauDiv_pos h0).le

end Runner
