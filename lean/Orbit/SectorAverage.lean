import Orbit.SectorPairs

noncomputable section
open Finset
namespace Runner
namespace Sectors

variable {S P : Finset ℕ} {h Z M i : ℕ} {x : ℝ}

lemma shield_of_mem (hi : i ∈ S) (hp : 0 < i) (hz : 0 < Z) :
    Shields S Z (red i Z * red Z i).primeFactors := by
  refine ⟨primeSet _,?_⟩
  intro p he
  have := he i hi
  rw [← ord_prime_mem,ord_mul (red_pos hp _) (red_pos hz _),ord_red hp hz,ord_red hz hp]
  omega

lemma shield_bound (hp : 0 < i) (hz : 0 < Z) (hm : red i Z * red Z i ≤ 2^M) :
    (red i Z * red Z i).primeFactors.card ≤ M := by
  have hh := mul_pos (red_pos hp Z) (red_pos hz i)
  exact (pow_le_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp
    ((radical_size (primeSet _)).trans ((Nat.le_of_dvd hh (radical_dvd hh)).trans hm))

lemma sector_total (ha : Shields S Z P) (hh : Active h) (H : ValGap h S)
    (hs : PosSet S) (hz : 0 < Z)
    (hb : ∀ i ∈ S, red i Z * red Z i ≤ M)
    (hf : ∀ i ∈ S, Funded h x (red i Z) (red Z i)) :
    (S.card:ℝ) ≤ (1+Real.log M)*bp (x/h) * ∑ Q ∈ P.powerset, factor h Q := by
  rw [mul_sum]
  apply card_groups (zone h S Z P) P.powerset _ (fun _ _ => mem_powerset.mpr (filter_subset ..))
  intro Q _ J hj e
  change (J.card:ℝ) ≤ (1+Real.log M)*bp (x/h)*factor h Q
  rw [mul_assoc]
  apply interval_bound (a:=fun i => (word h S Z i).1) (b:=fun i => (word h S Z i).2)
    (fun _ _ => bag_pos ..) (fun _ _ => bag_pos ..)
  · exact fun i hi => (first_le ha hh H (hj hi) (hs _ (hj hi)) hz).trans (hb _ (hj hi))
  · intro i hi
    rw [← e i hi]
    exact sector_scale ha hh H (hj hi) (hs i (hj hi)) hz (hf i (hj hi))
  · intro i hi j hg eqn
    exact read_word ha hs hz hh H (hj hi) (hj hg) ((e i hi).trans (e j hg).symm) eqn
  exact mul_nonneg (bp_nn _) (factor_nn ..)

end Sectors
end Runner
