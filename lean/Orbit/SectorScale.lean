import Orbit.SectorDivisor

noncomputable section
open Finset
namespace Runner
namespace Sectors

def Funded (h : ℕ) (x : ℝ) (a b : ℕ) :=
  ∃ F, Repairable h a F ∧ (↑(a*b):ℝ)^2 ≤ bp (2*x) * (↑(F^2 * res h b):ℝ)

def factor (h : ℕ) (P : Finset ℕ) : ℝ :=
  (radical P:ℝ)^(-((pay h:ℝ)/h))

variable {S P : Finset ℕ} {Z h i : ℕ} {x A B : ℝ}

lemma factor_nn (h : ℕ) (P : Finset ℕ) : 0 ≤ factor h P :=
  Real.rpow_nonneg (Nat.cast_nonneg _) _

lemma root_scale (hh : Active h) (ha : 0 < A) (hb : 0 < B)
    (he : A^(2*h) * B^(2*pay h) ≤ bp (2*x)) :
    A ≤ bp (x/h) * B^(-((pay h:ℝ)/h)) := by
  rw [← bp_bits ha,← bp_bits hb,bp_pow,bp_pow,← bp_add,bp_le] at he
  rw [← bp_bits ha,← bp_bits hb,bp_rpow,← bp_add,bp_le,
    show x/h+bits B * -((pay h:ℝ)/h)=(x-bits B*pay h)/h by ring]
  rw [le_div_iff₀ (Nat.cast_pos.mpr hh.pos)]
  push_cast at he
  linarith only [he]

lemma sector_scale (ha : Shields S Z P) (hh : Active h) (H : ValGap h S) (hi : i ∈ S)
    (hp : 0 < i) (hz : 0 < Z) (hf : Funded h x (red i Z) (red Z i)) :
    (resources h S Z i:ℝ) ≤ bp (x/h) * factor h (zone h S Z P i) := by
  obtain ⟨F,hr,he⟩ := hf
  have hd := sector_dvd ha hh H hi hp hz hr
  have hn := pow_pos (mul_pos (red_pos hp Z) (red_pos hz i)) 2
  have hr' := mul_pos (pow_pos hr.1 2) (res_pos h (red Z i))
  have hc := Nat.cast_le (α:=ℝ) |>.mpr (Nat.le_of_dvd hn hd)
  rw [Nat.cast_pow] at hc
  apply root_scale hh (Nat.cast_pos.mpr (resources_pos ..))
    (Nat.cast_pos.mpr (radical_pos (zone_prime ha h i)))
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr hr' : (0:ℝ)<↑(F^2 * res h (red Z i)))
  refine le_trans ?_ (hc.trans he)
  rw [mul_assoc (_ * _) (F^2)]
  push_cast;exact le_rfl

end Sectors
end Runner
