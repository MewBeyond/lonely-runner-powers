import Orbit.Restoring
import Orbit.Narrow

noncomputable section
open Finset
namespace Runner

def chargeBound (H eps z x : ℝ) :=
  H/((72/100)^2*(1-eps))*max ((1+eps)*z) (eps+x)

variable {k h a b c T H eps z x m W : ℝ} {S : Finset ℕ}

lemma charge_pos (hH : 0 < H) (he : 0 ≤ eps) (hu : eps < 1)
    (hz : 0 ≤ z) : 0 ≤ chargeBound H eps z x := by
  unfold chargeBound
  have hp := sub_pos.mpr hu
  exact mul_nonneg (by positivity) ((show 0 ≤ (1+eps)*z by positivity).trans (le_max_left ..))

lemma weight_scale (hk : 0 < k) (hH : 0 < H) (he : 0 ≤ eps) (hu : eps < 1)
    (hm : 0 ≤ m) (hz : 0 ≤ z) (hx : 1 ≤ H*k*x)
    (g : (72/100 * W)^4 ≤ m^6 * (edgeScale eps (H*k) z / (1-eps))^2) :
    (W/k^2)^2 ≤ (m/k)^3 * chargeBound H eps z x := by
  have hp := sub_pos.mpr hu
  have gs : (72/100 * W)^2 ≤ m^3 * (edgeScale eps (H*k) z / (1-eps)) := by
    refine le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) ?_ ?_
    · have hf : 0 ≤ edgeScale eps (H*k) z :=
        (show 0 ≤ (1+eps)*(H*k)*z by positivity).trans (le_max_left ..)
      positivity
    rw [← pow_mul,mul_pow (m^3),← pow_mul]
    exact g
  have hc : edgeScale eps (H*k) z ≤ H*k * max ((1+eps)*z) (eps+x) := by
    unfold edgeScale
    rw [mul_max_of_nonneg _ _ (by positivity : 0 ≤ H*k)]
    apply max_le_max
    · exact le_of_eq (by ring)
    linarith
  replace gs := gs.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hc hp.le)
    (by positivity))
  unfold chargeBound
  field_simp at gs ⊢
  linarith

lemma Gauge.estimate_weight (G : Gauge a b c T H eps) (M : Midway k h S)
    (hz : 0 ≤ z) (hx : 1 ≤ H*k*x) (hz' : x ≤ z^9) :
    (midWeight k h a b c S)^2 ≤ (midFrac k h a b S)^3 * chargeBound H eps z x := by
  have hk := mul_pos G.Hpos M.kpos
  have hp : PosSet (middle h a b S) := fun v hv => M.pos v (mem_filter.mp hv).1
  have hw := narrow_bound hp hp (E:=selected k h a b c S) (filter_subset ..)
    le_rfl le_rfl G.lp G.up hk hz
    (hx.trans (mul_le_mul_of_nonneg_left hz' hk.le)) (G.ratio_box M)
  exact weight_scale M.kpos G.Hpos G.lp G.up (Nat.cast_nonneg _) hz hx hw

lemma weight_contradiction {s t D B : ℝ} (ht : 0 < t) (hs : t ≤ s)
    (hd : 0 ≤ D) (hb : 0 ≤ B) (hu : D < t^2) (hr : t^3*B < (t^2-D)^2)
    (h1 : s^2 ≤ W+D) (h2 : W^2 ≤ s^3*B) : False := by
  have hg := ht.trans_le hs
  have hx : s^2*(t^2-D) ≤ t^2*W := by
    linarith only [mul_le_mul_of_nonneg_left h1 (sq_nonneg t),
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.le hs 2) hd]
  have h3 := pow_le_pow_left₀ (mul_nonneg (sq_nonneg s) (sub_nonneg.mpr hu.le)) hx 2
  linarith only [h3,mul_lt_mul_of_pos_left hr (by positivity : 0 < s^4),
    mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ t^4),
    mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ s^3*t^3*B)]

lemma overhead_nn {e l r : ℝ} (he : 0 < e) (hu : e ≤ 1/12)
    (hl : 0 ≤ l) (hr : l ≤ delta) (hr' : 0 ≤ r) :
    0 ≤ overhead a c e l r := by
  have := cut_positive he hu
  have := sub_nonneg.mpr hr
  unfold overhead
  positivity

end Runner
