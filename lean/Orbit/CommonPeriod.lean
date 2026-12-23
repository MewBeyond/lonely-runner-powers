import Orbit.World

noncomputable section
open Finset
namespace Runner
namespace Trio

def initialPrimes (n : ℕ) := (range (n+1)).filter Nat.Prime
def multiplier (n B : ℕ) := pack (initialPrimes n) (fun p => Nat.log p B)

variable {S : Finset ℕ} {B v w p h n κ b l : ℕ}

lemma primes_initial (n : ℕ) : Primes (initialPrimes n) :=
  fun _ g => (mem_filter.mp g).2

lemma multiplier_pos (n B : ℕ) : 0 < multiplier n B :=
  pack_pos (primes_initial _) _

lemma initial_count (n : ℕ) : (initialPrimes n).card ≤ n := by
  have h : initialPrimes n ⊆ Icc 1 n := by
    intro p hp
    obtain ⟨hm,hg⟩ := mem_filter.mp hp
    exact mem_Icc.mpr ⟨hg.pos,Nat.lt_succ_iff.mp (mem_range.mp hm)⟩
  simpa using card_le_card h

lemma multiplier_size (hn : (initialPrimes n).card ≤ l) (hb : B=2^b) :
    multiplier n B ≤ 2^(b*l) := by
  have g : 0 < B := hb ▸ pow_pos (by decide) _
  calc
    _ ≤ B^(initialPrimes n).card := prod_le_pow_card _ _ _ fun _ _ =>
      Nat.pow_log_le_self _ g.ne'
    _ ≤ B^l := Nat.pow_le_pow_right g hn
    _ = _ := by rw [hb,pow_mul]

lemma multiplier_allowance (hn : (initialPrimes n).card ≤ l) (hb : B=2^b)
    (hw : 60+b*6+b*l ≤ κ) :
    (2:ℝ)^60 * (B:ℝ)^6 * multiplier n B ≤ bp κ := by
  rw [← bp_cast]
  suffices 2^60 * B^6 * multiplier n B ≤ 2^κ by exact_mod_cast this
  refine (Nat.mul_le_mul_left _ (multiplier_size hn hb)).trans ?_
  rw [hb,← pow_mul,← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by decide) hw

lemma multiplier_dvd (H : ValGap h S) (hs : PosSet S)
    (hn : B < (n+1)^h)
    (hv : v ∈ S) (hw : w ∈ S) (hB : high v w ≤ B) :
    red v w ∣ multiplier n B := by
  have hp := red_pos (hs v hv) w
  refine (Nat.factorization_le_iff_dvd hp.ne' (multiplier_pos n B).ne').mp ?_
  intro p
  change ord p (red v w) ≤ ord p (multiplier n B)
  by_cases hu : p ∈ (red v w).primeFactors
  · have hp' := Nat.prime_of_mem_primeFactors hu
    have h1 : 0 < ord p (red v w) := ord_prime_mem.mpr hu
    have h2 : h ≤ ord p (red v w) := by
      rw [ord_red (hs _ hv) (hs _ hw)] at h1 ⊢
      have := H.sep hw hv p (by omega)
      omega
    have ht : p^ord p (red v w) ≤ B := (Nat.le_of_dvd hp (Nat.ordProj_dvd ..)).trans
      ((le_max_left ..).trans hB)
    have h3 : p < n+1 := by
      by_contra! hge
      exact not_le.mpr hn ((Nat.pow_le_pow_left hge _).trans
        ((Nat.pow_le_pow_right hp'.pos h2).trans ht))
    rw [multiplier,ord_pack (primes_initial _),
      if_pos (show p ∈ initialPrimes n from mem_filter.mpr ⟨mem_range.mpr h3,hp'⟩)]
    exact Nat.le_log_of_pow_le hp'.one_lt ht
  rw [ord_of_not_mem hu]
  exact Nat.zero_le _

set_option maxHeartbeats 4000000 in
lemma primes362 : (initialPrimes 362).card = 72 := by decide +kernel

end Trio
end Runner
