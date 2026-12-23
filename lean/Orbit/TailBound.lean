import Orbit.TailScalar

noncomputable section
open Finset
namespace Runner

lemma gate_anti {a b : ℝ} (ha : 1/2 ≤ a) (hab : a ≤ b) :
    gateF b ≤ gateF a := by
  have ha' : 0 ≤ a := by linarith
  have hb := ha'.trans hab
  rw [gate_change ha',gate_change hb]
  let x := a/(1+a)
  let y := b/(1+b)
  have hx : 0 ≤ x := by unfold x; positivity
  have hy : 0 ≤ y := by unfold y; positivity
  have h : x ≤ y := by unfold x y; field_simp; linarith
  have v : 1-x ≤ 2*x := by unfold x; field_simp; linarith
  have e : 0 ≤ 2*(x^2+x*y+y^2)-(x+y) := by
    nlinarith [mul_le_mul_of_nonneg_left h hx,mul_le_mul_of_nonneg_left v hx,
      mul_le_mul_of_nonneg_left v hy,mul_le_mul_of_nonneg_left (show 1-y ≤ 2*y by linarith) hy]
  change y^2*(1-2*y) ≤ x^2*(1-2*x)
  nlinarith only [mul_nonneg (sub_nonneg.mpr h) e]

lemma root_bridge {x z : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1/2) (hz : 0 ≤ z)
    (h : rad4 x ≤ wt x + rad4 z * wt (1-x)) :
    gateF (rad4 x ^ 2) ≤ z := by
  have hp := rad4_nn hx
  have h0 : rad4 x ^ 2 ≤ 71/100 := by
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by norm_num)
    rw [← pow_mul]
    norm_num [rad4_four hx]
    linarith
  have h1 : 0 ≤ 1-x := by linarith
  rw [wt_root hx] at h
  have he : rad4 x - rad4 x ^ 3 ≤ rad4 z * wt (1-x) := by
    unfold rad4 at *
    linarith
  have ha : 0 < 1 - rad4 x^2 := by linarith
  have hb : 0 ≤ rad4 x - rad4 x^3 := by nlinarith only [mul_nonneg hp ha.le]
  have hc := pow_le_pow_left₀ hb he 4
  rw [mul_pow,rad4_four hz,wt_four h1] at hc
  unfold gateF
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (pow_pos ha 3)
  conv_rhs at hc => rw [← rad4_four hx]
  linarith only [hc]

lemma tail_scalar {x y z t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hh : x+y ≤ 1)
    (hxy : y ≤ x) (hz : 0 ≤ z) (hz' : z < gateF (71/100))
    (h : x ≤ wt x*wt y + rad4 z * (wt x * wt (1-y))) (ht : 0 < t)
    (htu : t ≤ 13/100) (hzt : z < gateF t) : rad4 x ^ 2 ≤ t ∧ gateF (rad4 x ^ 2) ≤ z := by
  have h1 : rad4 z ≤ 2/5 := by
    apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (by norm_num)
    rw [rad4_four hz]
    exact hzt.le.trans ((gate_mono ht.le htu (by norm_num)).trans (by norm_num [gateF]))
  have h2 : rad4 x ≤ wt y + rad4 z*wt (1-y) := by
    rcases hx.eq_or_lt with hx0|hx0
    · rw [←hx0]
      have hy1 : 0 ≤ 1-y := by linarith
      rw [show rad4 0 = 0 from Real.zero_rpow (by norm_num)]
      exact add_nonneg (wt_nonneg hy) (mul_nonneg (rad4_nn hz) (wt_nonneg hy1))
    apply le_of_mul_le_mul_left _ (wt_pos hx0)
    have e : wt x * rad4 x = x := by
      rw [wt_root hx]
      exact (show rad4 x ^ 3 * rad4 x = rad4 x ^ 4 by ring).trans (rad4_four hx)
    rw [e]
    linarith
  have h3 := tail_half hx hy (by linarith) (rad4_nn hz) h1 h2
  have b := root_bridge hx h3 hz (h2.trans (tail_mono hy hxy h3 (rad4_nn hz) h1))
  refine ⟨?_,b⟩
  by_contra! h4
  rcases le_total (rad4 x ^ 2) (1/2) with hi|hi
  · exact hzt.not_ge ((gate_mono ht.le h4.le hi).trans b)
  have h5 : rad4 x ^ 2 ≤ 71/100 := by
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by norm_num)
    rw [← pow_mul]
    norm_num [rad4_four hx]
    linarith
  exact hz'.not_ge ((gate_anti hi h5).trans b)

end Runner
