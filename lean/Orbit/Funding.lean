import Orbit.WitnessRatio

noncomputable section
open Finset
namespace Runner
namespace Sectors

variable {h a b F D : ℕ} {x t : ℝ}

lemma fund (hr : Repairable h a F) (hd : 0 < D)
    (he : bp (2*t) ≤ (↑(res h b * D):ℝ))
    (hl : (↑(a*b*D):ℝ) ≤ bp x * F) :
    Funded h (x-t) a b := by
  refine ⟨F,hr,?_⟩
  rw [mul_sub,bp_sub,div_mul_eq_mul_div,le_div_iff₀ (bp_pos _)]
  have h₁ : bp (2*t) ≤ (res h b:ℝ)*D^2 := by
    rw [Nat.cast_mul] at he
    exact he.trans (mul_le_mul_of_nonneg_left
      (le_self_pow₀ (by exact_mod_cast hd : 1 ≤ (D:ℝ)) (by decide)) (Nat.cast_nonneg _))
  refine le_trans (mul_le_mul_of_nonneg_left h₁ (sq_nonneg _)) ?_
  have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hl 2)
    (Nat.cast_nonneg (α:=ℝ) (res h b))
  rw [show bp (2*x) = bp x^2 by rw [bp_pow];push_cast;ring_nf]
  push_cast at h₂ ⊢
  linarith only [h₂]

lemma short_product {j : ℕ} (ha : a ≤ 2*(2^j)^2) (hb : b ≤ 2^j) :
    a*b ≤ 2^(3*j+1) := by
  refine (Nat.mul_le_mul ha hb).trans_eq ?_
  rw [pow_succ 2 (3*j),mul_comm 3,pow_mul]
  ring

lemma direct_fund {j : ℕ} (ha : a ≤ 2*(2^j)^2)
    (hD : 0 < D) (hb : 0 < b) (hc : b*D ≤ 2^j) (ht : bp (2*t) ≤ res h (b*D)) :
    Funded h (1+3*j-t) a b := by
  have hs := res_scales h hb hD
  have hg := Nat.le_of_dvd (mul_pos (res_pos h b) hD) hs
  apply fund (free_repair h a) hD (ht.trans (Nat.cast_le.mpr hg))
  rw [Nat.cast_one,mul_one,show bp (1+3*(j:ℝ))=(↑(2^(3*j+1):ℕ):ℝ) by
    rw [bp_cast];push_cast;congr 1;ring]
  rw [mul_assoc]
  exact Nat.cast_le.mpr (short_product ha hc)

end Sectors
end Runner
