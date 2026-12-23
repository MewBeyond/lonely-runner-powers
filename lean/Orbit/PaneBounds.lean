import Orbit.PaneLoss

noncomputable section
open Finset
namespace Runner

namespace Pane
variable {W : Pane} {t r : ℝ}

lemma Proper.large (hw : W.Proper) (ha : 3/2 ≤ W.A) : 1/6 ≤ W.tax := by
  apply le_of_mul_le_mul_right _ hw.en
  rw [hw.tax_eq,← hw.avg_eq,← avg_scale]
  rcases le_total 1 W.F with h|h
  · refine avg_mono ((Band.cont (continuous_id.sub continuous_const) ..).scale _)
      hw.def_band (fun y hy => ?_)
    exact mul_le_mul_of_nonneg_right (loss_high (h.trans_lt hy.1))
      (sub_nonneg.mpr (hw.flo.trans hy.1.le))
  have v : (1:ℝ) ≤ 3/2 := by norm_num
  have hv : W.F ≤ 3/2 := h.trans v
  let f := fun t => 1/6*(t-W.C)
  have hf : Band W.F W.A f := Band.cont (by unfold f;fun_prop) ..
  change avg W.F W.A f ≤ _
  rw [← avg_join hv ha (hf.shrink le_rfl ha) (hf.shrink hv le_rfl),
    ← avg_join hv ha (hw.def_band.shrink le_rfl ha) (hw.def_band.shrink hv le_rfl)]
  refine add_le_add ?_ (avg_mono (hf.shrink hv le_rfl)
    (hw.def_band.shrink hv le_rfl) (fun y hy => mul_le_mul_of_nonneg_right
      (loss_high (v.trans_lt hy.1)) (sub_nonneg.mpr ((hw.flo.trans hv).trans hy.1.le))))
  trans avg 1 (3/2) (fun y => 1/2*(y-W.C))
  · unfold f
    rw [avg_scale,avg_scale,avg_line hv,avg_line v]
    have h1 := hw.nn.trans hw.flo
    nlinarith [mul_nonneg h1 (sub_nonneg.mpr hw.flo),hw.nn]
  refine le_trans (avg_mono ((Band.cont (continuous_id.sub continuous_const) ..).scale _)
    (hw.def_band.shrink h ha) ?_) (avg_widen (hw.def_band.shrink le_rfl ha) h
      le_rfl (fun _ hy => hw.def_nn hy.1.le))
  intro y hy
  have h1 := hy.1
  have h2 := hy.2
  have hl : loss y = 1/2 := by unfold loss;split_ifs <;> linarith
  rw [deficit,hl]

lemma Proper.lo_cut (hw : W.Proper) (hc : 0 ≤ t) (he : W.tax ≤ t^2) (ht : t < 1) :
    1/2-t*W.len ≤ W.F := by
  have h := hw.left_lt (he.trans_lt (by nlinarith))
  have hz : W.lowerFrac ≤ t := by nlinarith [hw.frac,hw.high_nn]
  have hz' := (div_le_iff₀ hw.width).mp hz
  have hl : 1/2 ≤ W.lo := le_min h.le (le_max_right ..)
  linarith

lemma Proper.peak_cut (hw : W.Proper) (he : W.tax ≤ t^2) (ht : 6*t^2 < 1) :
    W.A ≤ 1/(1-6*t^2) := by
  have h := hw.right_lt (he.trans_lt (by linarith))
  have hz : W.upperFrac ≤ 6*t^2 := by nlinarith [hw.frac,sq_nonneg W.lowerFrac]
  have hz' := (div_le_iff₀ hw.width).mp hz
  have hl : W.hi ≤ 1 := min_le_of_right_le (max_le h.le le_rfl)
  rw [le_div_iff₀ (by linarith)]
  unfold len at hz'
  nlinarith [mul_nonneg hw.lower (sq_nonneg t)]

lemma Proper.upper_lowerBound (hw : W.Proper) :
    max (1-1/W.A) 0 ≤ W.upperFrac := by
  refine max_le ?_ hw.high_nn
  rcases le_total W.A 1 with g|g
  · exact (sub_nonpos.mpr ((le_div_iff₀ hw.upper).mpr (by simpa using g))).trans hw.high_nn
  rcases le_total 1 W.F with h|h
  · rw [upperFrac,hi,max_eq_left h,min_eq_right hw.top.le,show W.A-W.F = W.len by rfl,div_self hw.width.ne']
    exact sub_le_self _ (by have := hw.upper;positivity)
  have hh : W.hi ≤ 1 := min_le_of_right_le (max_le h le_rfl)
  rw [one_sub_div hw.upper.ne', upperFrac,div_le_div_iff₀ hw.upper hw.width]
  unfold len
  nlinarith [(mul_le_mul_of_nonneg_right hh hw.upper.le),hw.lower,mul_nonneg hw.lower (sub_nonneg.mpr g)]
end Pane
end Runner
