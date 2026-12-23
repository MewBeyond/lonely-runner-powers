import Orbit.CubicIndex

noncomputable section
open Finset
namespace Runner
def tower (n : ℕ) : ℕ := 2^(2^n : ℕ)
def cubicThreshold : ℕ := tower (26*Trio.cubicIndex)
def quarticThreshold : ℕ := 2^500000

variable {k : ℕ}

lemma power_compare {a b : ℕ} (h : a < b) : (2:ℕ)^a < 2^b :=
  (pow_lt_pow_iff_right₀ (by decide : (1:ℕ)<2)).mpr h

lemma tower_compare {a b : ℕ} (h : a < b) : tower a < tower b := power_compare (power_compare h)

theorem cubic_ceiling : cubicThreshold < tower (2^45) := tower_compare Trio.cubicIndex_range.2

lemma threshold_pos {n : ℕ} (ht : 2^n ≤ k) : 0 < k :=
  (pow_pos (by decide : 0 < (2:ℕ)) _).trans_le ht

lemma power_bits {n : ℕ} (ht : 2^n ≤ k) : (n:ℝ) ≤ bits k := by
  rw [← bits_cast n]
  exact bits_mono (Nat.cast_pos.mpr (by positivity)) (Nat.cast_le.mpr ht)

lemma tower_bits {n : ℕ} (ht : tower n ≤ k) : bp n ≤ bits k := by
  rw [← bp_cast];exact power_bits ht

lemma cubic_bits (ht : cubicThreshold ≤ k) :
    bp (26*(Trio.cubicIndex:ℝ)) ≤ bits k := by
  have he := tower_bits (n:=26*Trio.cubicIndex) ht
  rwa [Nat.cast_mul,Nat.cast_ofNat] at he

lemma quartic_bits (ht : quarticThreshold ≤ k) : 500000 ≤ bits k := by
  have he := power_bits (n:=500000) ht
  rwa [Nat.cast_ofNat] at he

lemma many_cubic (ht : cubicThreshold ≤ k) : (2:ℝ)^40 ≤ bits k := by
  have he := (bp_mono Trio.cubicIndex_range.1).trans (cubic_bits ht)
  rwa [show bp 40 = 2^40 by norm_num [bp]] at he

end Runner
