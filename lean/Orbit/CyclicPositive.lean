import Orbit.CyclicFourth

noncomputable section
open Finset
namespace Runner
namespace Graphs

variable {n : ℕ} [NeZero n] {B : Finset (ZMod n)} {d : ZMod n}

lemma in_four (hb : B.Nonempty) (hd : ∀ r ∈ large B, 0 ≤ (phase r d).re) :
    d ∈ four B := by
  by_contra he
  let f := fun r => 16*(n:ℝ)*(amp B r^2*(phase r d).re) + B.card^3 * amp B r
  have hf (r : ℕ) (hr : r ∈ range n) : 0 ≤ f r := by
    have h := amp_nn B r
    by_cases h' : (B.card:ℝ)^3 ≤ 16*n*amp B r
    · have g := hd r (mem_filter.mpr ⟨hr,h'⟩)
      unfold f;positivity
    have ht := (abs_le.mp ((Complex.abs_re_le_norm _).trans_eq (phase_norm r d))).1
    unfold f
    have h1 : (0:ℝ) ≤ 16*n*amp B r^2 := by positivity
    linarith only [mul_le_mul_of_nonneg_right ht h1,mul_le_mul_of_nonneg_right
      (le_of_not_ge h') h]
  have h₀ := single_le_sum hf (mem_range.mpr (NeZero.pos n))
  unfold f at h₀
  rw [sum_add_distrib,← mul_sum,← mul_sum,missing he,amp_sum,
    phase_zero,Complex.one_re,amp_at_zero] at h₀
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hc : 0 < (B.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hb)
  linarith only [h₀,mul_pos hn (pow_pos hc 4),pow_pos hc 5]

lemma phase_near (d : ZMod n) (r : ℕ) {z : ℤ}
    (hz : (z:ZMod n) = r*d) (hs : 4*|(z:ℝ)| ≤ n) :
    0 ≤ (phase r d).re := by
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  rw [phase_nat r d hz,rootC]
  let x := (z:ℝ)/n*(2*Real.pi)
  have he : (z:ℂ)/n*(2*Real.pi*Complex.I)=(x:ℂ)*Complex.I := by
    unfold x;push_cast;ring
  rw [he,Complex.exp_ofReal_mul_I_re]
  apply Real.cos_nonneg_of_mem_Icc
  rw [Set.mem_Icc,← abs_le]
  rw [show x=(z:ℝ)/n*(2*Real.pi) from rfl,abs_mul,abs_div,
    abs_of_pos hn,abs_of_pos (mul_pos two_pos Real.pi_pos),div_mul_eq_mul_div,div_le_iff₀ hn]
  linarith only [mul_le_mul_of_nonneg_right hs Real.pi_pos.le]

end Graphs
end Runner
