import Orbit.SectorWords
import Orbit.OrderFees

noncomputable section
open Finset
namespace Runner
namespace Sectors

def radical (P : Finset ℕ) : ℕ := ∏ p ∈ P, p

variable {S P : Finset ℕ} {Z h i F : ℕ}

lemma radical_pos (hp : Primes P) : 0 < radical P := prod_pos fun p e => (hp p e).pos

lemma radical_ord (hp : Primes P) (p : ℕ) :
    ord p (radical P) = if p ∈ P then 1 else 0 := by
  simpa [pack,radical] using ord_pack hp (fun _ => 1) p

lemma radical_size (hp : Primes P) : 2^P.card ≤ radical P := by
  simpa [radical] using prod_le_prod' (s:=P) (f:=fun _ => (2:ℕ)) (g:=id)
    (fun p e => (hp p e).two_le)

lemma radical_dvd (hn : 0 < i) : radical i.primeFactors ∣ i := by
  apply (Nat.factorization_le_iff_dvd (radical_pos (primeSet _)).ne' hn.ne').mp
  intro p
  change ord p _ ≤ ord p _
  rw [radical_ord (primeSet _)]
  split
  next h => exact ord_prime_mem.mpr h
  exact Nat.zero_le _

lemma zone_prime (ha : Shields S Z P) (h i : ℕ) : Primes (zone h S Z P i) :=
  ha.1.sub (filter_subset _ P)

lemma sector_dvd (ha : Shields S Z P) (hh : Active h) (H : ValGap h S) (hi : i ∈ S)
    (hp : 0 < i) (hz : 0<Z) (hr : Repairable h (red i Z) F) :
    (resources h S Z i)^(2*h) * (radical (zone h S Z P i))^(2*pay h) *
      F^2 * res h (red Z i) ∣ (red i Z * red Z i)^2 := by
  have hp₁ := pow_pos (resources_pos h S Z i) (2*h)
  have hp₂ := pow_pos (radical_pos (zone_prime ha h i)) (2*pay h)
  have hp₃ := pow_pos hr.1 2
  have hp₄ := res_pos h (red Z i)
  have hp₅ := mul_pos (red_pos hp Z) (red_pos hz i)
  apply (Nat.factorization_le_iff_dvd (mul_pos (mul_pos (mul_pos hp₁ hp₂) hp₃) hp₄).ne'
    (pow_pos hp₅ _).ne').mp
  intro p
  change ord p _ ≤ ord p _
  rw [ord_mul (mul_pos (mul_pos hp₁ hp₂) hp₃) hp₄,ord_mul (mul_pos hp₁ hp₂) hp₃,
    ord_mul hp₁ hp₂,ord_pow,ord_pow,ord_pow,ord_pow,
    ord_resources,radical_ord (zone_prime ha h i),ha.eq_bit,ord_mul (red_pos hp _) (red_pos hz _)]
  exact local_payment hh H hi hp hz hr p

end Sectors
end Runner
