import Orbit.PrimeChecks

noncomputable section
open Finset
namespace Runner

def damp (p : ℕ) := (p:ℝ)^(-(2/9):ℝ)
def ps (n : ℕ) := (n:ℝ)^(-(4/3):ℝ)
def basic (p : ℕ) := ((p-17:ℕ):ℝ) / ((p-1:ℕ):ℝ)
def discount (p : ℕ) := if p ∈ small then basic p else 1
def vUp (p : ℕ) := (upN p:ℝ) / 100000000
def tUp (p : ℕ) := (testN p:ℝ) / 1000000
def cUp (p : ℕ) := (costN p:ℝ) / 10000
def pLo (p : ℕ) := (lowN p:ℝ) / 100000000
def price (p : ℕ) := if p ∈ small then cUp p else 1
def waste (p : ℕ) := if p ∈ small then tUp p ^ 3 else 156/100 * ps p

variable {p n : ℕ}

lemma damp_nn (p : ℕ) : 0 ≤ damp p := Real.rpow_nonneg (by positivity) _
lemma ps_nn (n : ℕ) : 0 ≤ ps n := Real.rpow_nonneg (by positivity) _
lemma damp_pos (hp : p.Prime) : 0 < damp p :=
  Real.rpow_pos_of_pos (by exact_mod_cast hp.pos) _
lemma damp_lt (hp : p.Prime) : damp p < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by norm_num)
lemma ps_lt (hp : p.Prime) : ps p < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by norm_num)

lemma basic_nn (p : ℕ) : 0 ≤ basic p := by unfold basic; positivity

lemma basic_le (p : ℕ) : basic p ≤ 1 := by
  unfold basic
  by_cases he : p ≤ 1
  · rw [Nat.sub_eq_zero_of_le he]; simp
  rw [div_le_iff₀ (by exact_mod_cast (show 0 < p-1 by omega)), one_mul]
  exact_mod_cast show p-17 ≤ p-1 by omega

lemma discount_range (p : ℕ) : 0 ≤ discount p ∧ discount p ≤ 1 := by
  unfold discount
  split
  exacts [⟨basic_nn p,basic_le p⟩,⟨zero_le_one,le_rfl⟩]

lemma damp6 (p : ℕ) : damp p ^ 6 = ps p := by
  unfold damp ps
  rw [← Real.rpow_mul_natCast (by positivity)]
  norm_num

lemma damp18 (hp : 0 < p) : (p:ℝ)^4 * (damp p ^ 2)^9 = 1 := by
  have h : 0 < (p:ℝ) := by exact_mod_cast hp
  unfold damp
  rw [← pow_mul,← Real.rpow_mul_natCast h.le]
  norm_num
  exact mul_inv_cancel₀ (by positivity)

lemma ps3 (hn : 0 < n) : (n:ℝ)^4 * ps n ^3 = 1 := by
  have h : 0 < (n:ℝ) := by exact_mod_cast hn
  unfold ps
  rw [← Real.rpow_mul_natCast h.le]
  norm_num
  exact mul_inv_cancel₀ (by positivity)

lemma damp_small (hs : p ∈ small) : damp p ^2 ≤ vUp p ∧ vUp p < 1 := by
  have hp := (small_mem.mp hs).1.pos
  have h := tests p hs
  have h1 := h.1
  have h2 : (100000000:ℝ)^9 ≤ (p:ℝ)^4 * (upN p:ℝ)^9 := by exact_mod_cast h.2.1
  constructor
  · apply le_of_pow_le_pow_left₀ (by decide : (9:ℕ) ≠ 0) (by unfold vUp; positivity)
    apply le_of_mul_le_mul_left _ (pow_pos (by exact_mod_cast hp : (0:ℝ) < p) 4)
    rw [damp18 hp]
    unfold vUp
    rw [div_pow,← mul_div_assoc,le_div_iff₀ (by norm_num),one_mul]
    exact h2
  · unfold vUp
    rw [div_lt_iff₀ (by norm_num),one_mul]
    exact_mod_cast h1

lemma ps_small (hs : p ∈ small) : pLo p ≤ ps p := by
  have hp := (small_mem.mp hs).1.pos
  have h : (p:ℝ)^4 * (lowN p:ℝ)^3 ≤ 100000000^3 := by
    obtain ⟨-,-,-,-,-,-,-,-,-,bound⟩ := tests p hs
    exact_mod_cast bound
  apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (ps_nn p)
  apply le_of_mul_le_mul_left _ (pow_pos (by exact_mod_cast hp : (0:ℝ) < p) 4)
  unfold pLo
  rw [ps3 hp,div_pow,← mul_div_assoc,div_le_iff₀ (by norm_num),one_mul]
  exact h

end Runner
