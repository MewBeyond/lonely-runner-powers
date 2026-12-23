import Orbit.Concentrate

noncomputable section
open Finset
namespace Runner

structure Gauge (a b c T H eps : ℝ) : Prop where
  a0 : 0 < a
  a1 : a < 1/2
  b0 : 0 < b
  b1 : b < 1/2
  c0 : 0 < c
  c1 : 6*c^2 < 1
  hp : 1 ≤ H
  lp : 0 ≤ eps
  up : eps < 1
  hi : 1/(1-6*c^2) ≤ T
  right : 2*T*((1:ℝ)/2+b) / ((1/2-a)+(1/2+b)) ≤ H
  cp : 0 ≤ 1/2-c*(T*(1/2+b))
  left : (1-eps)*H ≤
    2*(1/2-c*(T*(1/2+b)))*(1/2-a)/((1/2-a)+(1/2+b)-2*(1/2-a)*(1/2+b))

variable {k h a b c T H eps r s A X Y d u : ℝ} {v w : ℕ}

lemma peak_ratio (hk : 0 < k) (hh : 0 < h) (hv : 0 < v) (hw : 0 < w)
    (h1 : cap h v < 1) (h2 : cap h w < 1) :
    co v w / k = 2 * (pane k h v w).A * cap h v / (cap h v + cap h w) := by
  have hx := cap_pos hh hv
  have hy := cap_pos hh hw
  simp only [pane,peak]
  field_simp
  linear_combination pair_ratio h1 h2

lemma denominator_pos (hx : 0 < X) (hy : 0 < Y) (hx' : X < 1) (hy' : Y < 1) :
    0 < X+Y-2*X*Y := by nlinarith

lemma floor_ratio (hk : 0 < k) (hh : 0 < h) (hv : 0 < v) (hw : 0 < w)
    (h1 : cap h v < 1) (h2 : cap h w < 1) :
    co v w / k = 2 * (pane k h v w).F * cap h v /
      (cap h v + cap h w - 2 * cap h v * cap h w) := by
  have hx := cap_pos hh hv
  have hy := cap_pos hh hw
  have he := denominator_pos hx hy h1 h2
  have hf := harmonic_len hh hv hw h1 h2 k
  rw [Pane.len] at hf
  rw [peak_ratio hk hh hv hw h1 h2,show (pane k h v w).F =
    (pane k h v w).A-(pane k h v w).A*harmony (cap h v) (cap h w) by linarith only [hf]]
  unfold harmony
  field_simp

lemma ratio_up (ha : 0 ≤ A) (ht : A ≤ T) (hd : 0 < d) (hg : d ≤ Y) (hx : 0 < X)
    (hf : X ≤ u) : 2*A*X/(X+Y) ≤ 2*T*u/(d+u) := by
  have hy := hd.trans_le hg
  have hu := hx.trans_le hf
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have g := mul_le_mul hg hf hx.le hy.le
  linarith only [mul_le_mul_of_nonneg_left g ha,
    mul_le_mul_of_nonneg_right ht (show 0 ≤ u*(X+Y) by positivity)]

lemma ratio_down (hs : 0 ≤ s) (ht : s ≤ A)
    (hd : 0 < d) (hd' : d ≤ 1/2) (hu : u < 1)
    (h1 : d ≤ X) (h2 : X ≤ u) (h3 : d ≤ Y) (h4 : Y ≤ u) :
    2*s*d/(d+u-2*d*u) ≤ 2*A*X/(X+Y-2*X*Y) := by
  have hx := hd.trans_le h1
  have hy := hd.trans_le h3
  have hl := denominator_pos hd (hx.trans_le h2) (by linarith) hu
  have hr := denominator_pos hx hy (h2.trans_lt hu) (h4.trans_lt hu)
  rw [div_le_div_iff₀ hl hr]
  have h5 : d*(X+Y-2*X*Y) ≤ X*(d+u-2*d*u) := by
    linarith only [mul_nonneg (sub_nonneg.mpr h1) hy.le,
      mul_nonneg (mul_nonneg hx.le (by linarith : 0 ≤ 1-2*d)) (sub_nonneg.mpr h4)]
  linarith only [mul_le_mul_of_nonneg_left h5 hs,
    mul_le_mul_of_nonneg_right ht (mul_pos hx hl).le]

lemma Gauge.c_lt (G : Gauge a b c T H eps) : c < 1 := by nlinarith [G.c1]
lemma Gauge.Tpos (G : Gauge a b c T H eps) : 0 < T :=
  lt_of_lt_of_le (one_div_pos.mpr (sub_pos.mpr G.c1)) G.hi
lemma Gauge.Hpos (G : Gauge a b c T H eps) : 0 < H := zero_lt_one.trans_le G.hp
lemma Gauge.dpos (G : Gauge a b c T H eps) : 0 < 1/2-a := sub_pos.mpr G.a1
lemma Gauge.c_interval (G : Gauge a b c T H eps)
    (hk : 0 < k) (hh : 0 < h) (hv : 0 < v) (hw : 0 < w)
    (lv : 1/2-a ≤ cap h v) (uv : cap h v ≤ 1/2+b)
    (lw : 1/2-a ≤ cap h w) (uw : cap h w ≤ 1/2+b)
    (ht : levy k h v w ≤ c^2) :
    (1-eps)*(H*k) ≤ co v w ∧ co v w ≤ H*k := by
  have u : 1/2+b < 1 := by linarith [G.b1]
  have hv' := uv.trans_lt u
  have hw' := uw.trans_lt u
  have hq := pane_proper hk hh hv hw
  have g : (pane k h v w).tax ≤ c^2 := by
    rw [levy] at ht
    split at ht
    · linarith [G.c1]
    exact ht
  have tr := (hq.peak_cut g G.c1).trans G.hi
  have tl : 1/2-c*(T*(1/2+b)) ≤ (pane k h v w).F := by
    refine le_trans ?_ (hq.lo_cut G.c0.le g G.c_lt)
    have el : (pane k h v w).len ≤ T*(1/2+b) := by
      rw [harmonic_len hh hv hw hv' hw']
      exact mul_le_mul tr (harmonic_le (cap_pos hh hv) (cap_pos hh hw) uv uw)
        (harmonic_pos (cap_pos hh hv) (cap_pos hh hw)).le G.Tpos.le
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left el G.c0.le) _
  rw [← mul_assoc,← le_div_iff₀ hk,← div_le_iff₀ hk]
  constructor
  · rw [floor_ratio hk hh hv hw hv' hw']
    exact G.left.trans (ratio_down G.cp tl G.dpos (sub_le_self _ G.a0.le) u lv uv lw uw)
  rw [peak_ratio hk hh hv hw hv' hw']
  exact (ratio_up hq.upper.le tr G.dpos lw (cap_pos hh hv) uv).trans G.right

end Runner
