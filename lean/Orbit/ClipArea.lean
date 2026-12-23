import Orbit.PaneBounds

noncomputable section
open Finset
namespace Runner

namespace Pane

def ramp (W : Pane) (e t : ℝ) := min 1 ((t-W.F)/(W.len*e))
def fraction (W : Pane) (e : ℝ) := avg (1/2) 1 (W.clip e)/W.len

variable {W : Pane} {e t : ℝ}

lemma ramp_band (W : Pane) (e a b : ℝ) : Band a b (W.ramp e) := by
  apply Band.cont
  unfold ramp;fun_prop

lemma Proper.ramp_all (hw : W.Proper) (he : 0 < e) (hu : e ≤ 1) :
    avg W.F W.A (W.ramp e) = W.len*(1-e/2) := by
  let c := W.F+W.len*e
  have hl := hw.width
  have hp := mul_pos hl he
  have h : W.F ≤ c := le_add_of_nonneg_right hp.le
  have h' : c ≤ W.A := by
    have hle := mul_le_of_le_one_right hl.le hu
    unfold c len at *
    linarith
  have a : avg W.F c (W.ramp e) = avg W.F c (fun y => (y-W.F)/(W.len*e)) := by
    refine avg_congr fun y hy => min_eq_right ?_
    rw [div_le_iff₀ hp,one_mul]
    exact (sub_le_iff_le_add'.mpr hy.2.le)
  have b : avg c W.A (W.ramp e) = avg c W.A (fun _ => 1) := by
    refine avg_congr fun y hy => min_eq_left ?_
    rw [le_div_iff₀ hp,one_mul]
    exact le_sub_iff_add_le'.mpr hy.1.le
  rw [← avg_join h h' (ramp_band ..) (ramp_band ..),a,b,avg_div,avg_line h,avg_const h']
  unfold c
  have hh : W.A = W.len + W.F := by unfold len;ring
  rw [hh]
  field_simp
  ring

lemma Proper.ramp_low (hw : W.Proper) (he : 0 < e) :
    avg W.F W.lo (W.ramp e) ≤ W.len*(W.lowerFrac^2/(2*e)) := by
  have hl := hw.width
  refine (avg_mono (ramp_band ..)
    (Band.cont (show Continuous (fun y => (y-W.F)/(W.len*e)) by fun_prop) ..)
    (fun _ _ => min_le_right ..)).trans ?_
  rw [avg_div,avg_line hw.bounds.1,lowerFrac]
  field_simp
  exact le_of_eq (by ring)

lemma Proper.ramp_high (hw : W.Proper) (e : ℝ) :
    avg W.hi W.A (W.ramp e) ≤ W.len*W.upperFrac := by
  rw [upperFrac,mul_div_cancel₀ _ hw.width.ne',← mul_one (W.A-W.hi)]
  exact avg_const_le hw.bounds.2.2 (ramp_band ..) 1 fun _ _ => min_le_left ..

lemma Proper.clip_middle (hw : W.Proper) (he : 0 < e) :
    avg W.lo W.hi (W.ramp e) ≤ avg (1/2) 1 (W.clip e) := by
  by_cases h : W.lo < W.hi
  · have h1 : 1/2 ≤ W.lo := by
      refine le_min ?_ (le_max_right ..)
      by_contra! h1
      have hx : W.lo = W.A := min_eq_left (h1.le.trans (le_max_right ..))
      exact h.not_ge (hw.bounds.2.2.trans_eq hx.symm)
    have h2 : W.hi ≤ 1 := by
      by_contra! h2
      have hu : 1 < W.F := (lt_max_iff.mp (h2.trans_le (min_le_right ..))).resolve_right
        (lt_irrefl 1)
      have hx : W.hi = W.F := by rw [hi,max_eq_left hu.le,min_eq_right hw.top.le]
      exact h.not_ge (hx.trans_le hw.bounds.1)
    refine le_trans (le_of_eq ?_) (avg_widen (hw.clip_band he _ _) h1 h2
      (fun _ _ => (hw.clip_bounds he _).1))
    exact avg_congr fun t ht => by
      have ha : t ∈ Set.Icc W.F W.A :=
        ⟨hw.bounds.1.trans ht.1.le,ht.2.le.trans hw.bounds.2.2⟩
      rw [clip,chi_pos ha,one_mul,ramp]
  rw [avg_zero (le_of_not_gt h)]
  exact avg_nn fun _ _ => (hw.clip_bounds he _).1

lemma Proper.fraction_nn (hw : W.Proper) (he : 0 < e) : 0 ≤ W.fraction e :=
  div_nonneg (avg_nn fun _ _ => (hw.clip_bounds he _).1) hw.width.le

lemma Proper.fraction_leak (hw : W.Proper) (he : 0 < e) (hu : e ≤ 1/12) :
    1-e/2-W.tax/(2*e) ≤ W.fraction e := by
  obtain ⟨l,m,u⟩ := hw.bounds
  have h0 : W.lowerFrac^2 / (2*e) + W.upperFrac ≤ W.tax/(2*e) := by
    have g : 0 < 2*e := by positivity
    rw [div_add' _ _ _ g.ne']
    apply div_le_div_of_nonneg_right _ g.le
    nlinarith [hw.frac,hw.high_nn]
  have h := hw.ramp_all he (hu.trans (by norm_num))
  rw [← avg_join (l.trans m) u (ramp_band ..) (ramp_band ..),← avg_join l m
    (ramp_band ..) (ramp_band ..)] at h
  rw [fraction,le_div_iff₀ hw.width]
  linarith only [mul_le_mul_of_nonneg_left h0 hw.width.le,h,hw.ramp_low he,hw.ramp_high e,
    hw.clip_middle he]
end Pane
end Runner
