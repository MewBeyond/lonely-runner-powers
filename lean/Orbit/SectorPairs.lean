import Orbit.SectorScale
import Orbit.TreeSums
import Orbit.CountingTools

noncomputable section
open Finset
namespace Runner
namespace Sectors

variable {M : ℕ} {A : ℝ} {I : Finset ℕ}

lemma interval_bound {a b : ℕ → ℕ} (ha : ∀ i ∈ I, 0 < a i)
    (hb : ∀ i ∈ I, 0 < b i) (ht : ∀ i ∈ I, a i ≤ M)
    (hw : ∀ i ∈ I, (↑(a i*b i):ℝ) ≤ A)
    (hi : Set.InjOn (fun i => (a i,b i)) ↑I) (hp : 0 ≤ A) :
    (I.card:ℝ) ≤ (1+Real.log M)*A := by
  refine le_trans (card_groups a (Icc 1 M) (fun n => 1/(n:ℝ)*A)
    (fun i e => mem_Icc.mpr ⟨ha _ e,ht _ e⟩) ?_) ?_
  · intro n hn J hj hh
    have hn' : (0:ℝ) < n := Nat.cast_pos.mpr (mem_Icc.mp hn).1
    have hsub : J.image b ⊆ Icc 1 ⌊A/n⌋₊ := by
      intro m hm
      obtain ⟨i,e,rfl⟩ := mem_image.mp hm
      have he := hw i (hj e)
      rw [hh i e,Nat.cast_mul,mul_comm] at he
      exact mem_Icc.mpr ⟨hb _ (hj e),Nat.le_floor ((le_div_iff₀ hn').mpr he)⟩
    have hin : Set.InjOn b ↑J := fun i g j l e => hi (hj g) (hj l)
      (Prod.ext ((hh i g).trans (hh j l).symm) e)
    have hc := card_le_card hsub
    rw [card_image_of_injOn hin,Nat.card_Icc,Nat.add_sub_cancel] at hc
    change (J.card:ℝ) ≤ 1/n*A
    rw [mul_comm,← mul_div_assoc,mul_one]
    exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (div_nonneg hp hn'.le))
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (Trio.reciprocal_sum M) hp

variable {S P : Finset ℕ} {h Z i : ℕ} {x : ℝ}

lemma first_le (ha : Shields S Z P) (hh : Active h) (H : ValGap h S)
    (hi : i ∈ S) (hp : 0 < i) (hz : 0 < Z) :
    (word h S Z i).1 ≤ red i Z * red Z i := by
  have hd := sector_dvd ha hh H hi hp hz (free_repair _ _)
  have hn := pow_pos (mul_pos (red_pos hp Z) (red_pos hz i)) 2
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (Nat.zero_le _)
  apply Nat.le_of_dvd hn
  refine dvd_trans ?_ hd
  apply dvd_mul_of_dvd_left
  apply dvd_mul_of_dvd_left
  apply dvd_mul_of_dvd_left
  refine dvd_trans ?_ (pow_dvd_pow _ (show 2 ≤ 2*h from by have := hh.pos;omega))
  exact pow_dvd_pow_of_dvd (dvd_mul_right ..) _

end Sectors
end Runner
