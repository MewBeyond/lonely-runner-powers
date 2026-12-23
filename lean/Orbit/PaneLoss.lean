import Orbit.HarmRange

noncomputable section
open Finset
namespace Runner
open MeasureTheory

lemma loss_meas : Measurable loss := by
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
    (Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const
      (Measurable.ite (measurableSet_lt measurable_id measurable_const)
        measurable_const measurable_const))

lemma loss_high {t : ℝ} (h : 1 < t) : 1/6 ≤ loss t := by
  unfold loss
  split_ifs <;> linarith

namespace Pane

def deficit (W : Pane) (t : ℝ) := loss t * (t-W.C)
def tax (W : Pane) := avg W.F W.A W.deficit / W.energy
def lo (W : Pane) := min W.A (max W.F (1/2))
def hi (W : Pane) := min W.A (max W.F 1)
def lowerFrac (W : Pane) := (W.lo-W.F)/W.len
def upperFrac (W : Pane) := (W.A-W.hi)/W.len

variable {W : Pane} {x y : ℝ}
lemma Proper.bounds (hw : W.Proper) :
    W.F ≤ W.lo ∧ W.lo ≤ W.hi ∧ W.hi ≤ W.A :=
  ⟨le_min hw.top.le (le_max_left ..),min_le_min le_rfl (max_le_max le_rfl (by norm_num)),
    min_le_left ..⟩

lemma Proper.def_nn (hw : W.Proper) (h : W.F ≤ x) : 0 ≤ W.deficit x :=
  mul_nonneg (loss_range x).1 (sub_nonneg.mpr (hw.flo.trans h))

lemma Proper.def_band (hw : W.Proper) : Band W.F W.A W.deficit := by
  refine Band.pos (loss_meas.mul (measurable_id.sub measurable_const)) W.A (fun t ht => ?_)
  exact ⟨hw.def_nn ht.1.le,(mul_le_of_le_one_left (sub_nonneg.mpr (hw.flo.trans ht.1.le))
    (loss_range _).2).trans ((sub_le_self t hw.nn).trans ht.2.le)⟩

lemma Proper.tax_eq (hw : W.Proper) : W.tax*W.energy = avg W.F W.A W.deficit :=
  div_mul_cancel₀ _ hw.en.ne'

lemma Proper.tax_nn (hw : W.Proper) : 0 ≤ W.tax :=
  div_nonneg (avg_nn (fun _ h => hw.def_nn h.1.le)) hw.en.le

lemma Proper.tax_le (hw : W.Proper) : W.tax ≤ 1 := by
  rw [tax,div_le_iff₀ hw.en,one_mul,← hw.avg_eq]
  exact avg_mono hw.def_band (Band.cont (continuous_id.sub continuous_const) ..)
    fun _ ht => mul_le_of_le_one_left (sub_nonneg.mpr (hw.flo.trans ht.1.le)) (loss_range _).2

lemma Proper.low_cost (hw : W.Proper) :
    avg W.F W.lo W.deficit = (W.lo-W.F)*(W.lo+W.F-2*W.C)/2 := by
  rw [← avg_line hw.bounds.1]
  refine avg_congr fun t ht => ?_
  have eq : t < 1/2 := by
    have h := ht.2.trans_le (min_le_right .. : W.lo ≤ max W.F (1/2))
    exact (lt_max_iff.mp h).resolve_left ht.1.not_gt
  rw [deficit,loss,if_pos eq,one_mul]

lemma Proper.split (hw : W.Proper) {u v : ℝ} (h : W.F ≤ u) (g : u ≤ v) (r : v ≤ W.A) :
    W.tax*W.energy = avg W.F u W.deficit + avg u v W.deficit + avg v W.A W.deficit := by
  rw [hw.tax_eq,avg_join h g (hw.def_band.shrink le_rfl (g.trans r))
    (hw.def_band.shrink h r),avg_join (h.trans g) r (hw.def_band.shrink le_rfl r)
    (hw.def_band.shrink (h.trans g) le_rfl)]

lemma Proper.ends (hw : W.Proper) {d : ℝ} (hh : ∀ t ∈ Set.Ioo W.hi W.A, d ≤ loss t) :
    (W.lo-W.F)*(W.lo+W.F-2*W.C)/2 + d*((W.A-W.hi)*(W.A+W.hi-2*W.C)/2) ≤
    W.tax*W.energy := by
  obtain ⟨u,v,r⟩ := hw.bounds
  rw [hw.split u v r,hw.low_cost,← avg_line r,← avg_scale]
  refine add_le_add (le_add_of_nonneg_right (avg_nn fun _ h =>
    hw.def_nn (u.trans h.1.le))) ?_
  refine avg_mono ((Band.cont (continuous_id.sub continuous_const) ..).scale d)
    (hw.def_band.shrink (u.trans v) le_rfl) (fun t ht => ?_)
  exact mul_le_mul_of_nonneg_right (hh t ht) (sub_nonneg.mpr
    (hw.flo.trans ((u.trans v).trans ht.1.le)))

lemma gt_one (h : x ∈ Set.Ioo W.hi W.A) : 1 < x := by
  have h1 := (min_lt_iff.mp h.1).resolve_left h.2.not_gt
  exact (le_max_right ..).trans_lt h1

lemma Proper.ends_half (hw : W.Proper) (ha : W.A ≤ 3/2) :
    (W.lo-W.F)*(W.lo+W.F-2*W.C)/2 + (1/2)*((W.A-W.hi)*(W.A+W.hi-2*W.C)/2) ≤
    W.tax*W.energy := by
  refine hw.ends fun t ht => ?_
  have := gt_one ht
  have := ht.2.trans_le ha
  unfold loss
  split_ifs <;> linarith

lemma Proper.frac_low (hw : W.Proper) :
    W.lowerFrac^2 * W.energy ≤ (W.lo-W.F)*(W.lo+W.F-2*W.C)/2 := by
  obtain ⟨a,b,c⟩ := hw.bounds
  have ht := hw.width
  rw [lowerFrac,energy]
  field_simp
  unfold len
  have h := mul_nonneg (mul_nonneg (sub_nonneg.mpr hw.flo) (sub_nonneg.mpr a))
    (sub_nonneg.mpr (b.trans c))
  nlinarith only [h]

lemma Proper.frac_high (hw : W.Proper) :
    W.upperFrac * W.energy ≤ (W.A-W.hi)*(W.A+W.hi-2*W.C)/2 := by
  obtain ⟨a,b,c⟩ := hw.bounds
  have ht := hw.width
  rw [upperFrac,energy]
  field_simp
  nlinarith [a.trans b]

lemma Proper.frac (hw : W.Proper) : W.lowerFrac^2 + W.upperFrac/6 ≤ W.tax := by
  apply le_of_mul_le_mul_right _ hw.en
  have h := hw.ends (d:=1/6) (fun _ ht => loss_high (gt_one ht))
  linarith only [h,hw.frac_low,hw.frac_high]

lemma Proper.frac_half (hw : W.Proper) (ha : W.A ≤ 3/2) :
    W.lowerFrac^2 + W.upperFrac/2 ≤ W.tax := by
  apply le_of_mul_le_mul_right _ hw.en
  linarith only [hw.ends_half ha,hw.frac_low,hw.frac_high]

lemma Proper.low_nn (hw : W.Proper) : 0 ≤ W.lowerFrac :=
  div_nonneg (sub_nonneg.mpr hw.bounds.1) hw.width.le
lemma Proper.high_nn (hw : W.Proper) : 0 ≤ W.upperFrac :=
  div_nonneg (sub_nonneg.mpr hw.bounds.2.2) hw.width.le
lemma Proper.left_lt (hw : W.Proper) (ht : W.tax < 1) : 1/2 < W.A := by
  by_contra! h
  have he : W.lo = W.A := min_eq_left (h.trans (le_max_right ..))
  have eq : W.lowerFrac = 1 := by rw [lowerFrac,he];exact div_self hw.width.ne'
  nlinarith [hw.frac,hw.high_nn]

lemma Proper.right_lt (hw : W.Proper) (ht : W.tax < 1/6) : W.F < 1 := by
  by_contra! h
  have he : W.hi = W.F := by rw [hi,max_eq_left h,min_eq_right hw.top.le]
  have eq : W.upperFrac = 1 := by rw [upperFrac,he];exact div_self hw.width.ne'
  nlinarith [hw.frac,sq_nonneg W.lowerFrac]
end Pane
end Runner
