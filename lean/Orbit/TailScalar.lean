import Orbit.Base

noncomputable section
open Finset
namespace Runner

def rad4 (x : ℝ) := x^(1/4:ℝ)

lemma rad4_nn {x : ℝ} (hx : 0 ≤ x) : 0 ≤ rad4 x := Real.rpow_nonneg hx _
lemma rad4_four {x : ℝ} (hx : 0 ≤ x) : rad4 x ^ 4 = x := root4 hx

lemma rad4_mono {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : rad4 x ≤ rad4 y :=
  Real.rpow_le_rpow hx h (by norm_num)

lemma tangent_rad4 {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    3 * (x-y) ≤ 4 * rad4 x * (wt x - wt y) := by
  have e : rad4 x * wt x = x := by
    rw [wt_root hx]
    exact (show rad4 x * rad4 x ^ 3 = rad4 x ^ 4 by ring).trans (rad4_four hx)
  have a := (wt_tangent hy (rad4_nn hx)).1
  rw [rad4_four hx] at a
  linarith

lemma tail_mono {x y d : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1/2)
    (hd : 0 ≤ d) (hd' : d ≤ 2/5) :
    wt x + d*wt (1-x) ≤ wt y + d*wt (1-y) := by
  have yn := hx.trans hxy
  have x' : 0 ≤ 1-x := by linarith
  have y' : 0 ≤ 1-y := by linarith
  have lo : 3/4 ≤ rad4 (1-y) := by
    apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (rad4_nn y')
    rw [rad4_four y']
    linarith
  have up : rad4 y ≤ 1 := by
    apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) zero_le_one
    rw [rad4_four yn]
    linarith
  have hl := mul_le_mul_of_nonneg_right lo
    (sub_nonneg.mpr (wt_mono y' (show 1-y ≤ 1-x by linarith)))
  have hu := mul_le_mul_of_nonneg_right up (sub_nonneg.mpr (wt_mono hx hxy))
  have h1 := tangent_rad4 yn hx
  have h2 := tangent_rad4 y' x'
  have h3 : wt (1-x) - wt (1-y) ≤ y-x := by linarith
  linarith [mul_le_mul h3 hd' hd (sub_nonneg.mpr hxy)]

lemma tail_half {x y d : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hy' : y ≤ 1/2)
    (hd : 0 ≤ d) (hd' : d ≤ 2/5) (h : rad4 x ≤ wt y + d*wt (1-y)) :
    x ≤ 1/2 := by
  have a := tail_mono hy hy' le_rfl hd hd'
  norm_num at a
  have b : rad4 x ≤ 7/5*wt (1/2) := by
    linarith [mul_le_mul_of_nonneg_right hd' (wt_nonneg (show (0:ℝ) ≤ 1/2 by norm_num))]
  have q := pow_le_pow_left₀ (rad4_nn hx) b 4
  rw [rad4_four hx,mul_pow,wt_four (by norm_num : (0:ℝ) ≤ 1/2)] at q
  linarith

def gateF (t : ℝ) := t^2 * (1-t) / (1+t)^3

lemma gate_change {t : ℝ} (ht : 0 ≤ t) :
    gateF t = (t/(1+t))^2*(1-2*(t/(1+t))) := by
  unfold gateF
  field_simp
  ring

lemma gate_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hi : b ≤ 1/2) : gateF a ≤ gateF b := by
  have hb := ha.trans hab
  rw [gate_change ha,gate_change hb]
  let x := a/(1+a)
  let y := b/(1+b)
  have hx : 0 ≤ x := by unfold x; positivity
  have hy : 0 ≤ y := by unfold y; positivity
  have h : x ≤ y := by unfold x y; field_simp; linarith
  have v : 2*y ≤ 1-y := by unfold y; field_simp; linarith
  have e : 0 ≤ x+y-2*(x^2+x*y+y^2) := by
    nlinarith [mul_le_mul_of_nonneg_left h hx,mul_le_mul_of_nonneg_left v hx,
      mul_le_mul_of_nonneg_left v hy,mul_le_mul_of_nonneg_left (show 2*x ≤ 1-x by linarith) hx]
  change x^2*(1-2*x) ≤ y^2*(1-2*y)
  nlinarith only [mul_nonneg (sub_nonneg.mpr h) e]

end Runner
