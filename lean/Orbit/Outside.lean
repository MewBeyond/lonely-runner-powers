import Orbit.Band

noncomputable section
open Finset
namespace Runner
open MeasureTheory

/-- The good-time contribution after reciprocal change of variables. -/
def outside (k : ℝ) (S : Finset ℕ) (c : ℕ → ℝ) (y x : ℝ) :=
  y * chi (good k S c (1/y)) x

variable {a b k x y t : ℝ} {S : Finset ℕ} {c : ℕ → ℝ} {v : ℕ}

lemma outside_joint (k : ℝ) (S : Finset ℕ) (c : ℕ → ℝ) :
    Measurable (Function.uncurry (outside k S c)) := by
  have h : MeasurableSet {p : ℝ × ℝ | ∀ v ∈ S, 1/p.1 < distV k c v p.2} := by
    simp only [Set.setOf_forall]
    exact MeasurableSet.iInter fun v => MeasurableSet.iInter fun _ =>
      measurableSet_lt (measurable_const.div measurable_fst)
        ((distV_cont k c v).measurable.comp measurable_snd)
  exact measurable_fst.mul (measurable_const.indicator h)

lemma outside_bound (k : ℝ) (S : Finset ℕ) (c : ℕ → ℝ) (x : ℝ)
    (hy : 0 ≤ y) (hu : y ≤ b) : 0 ≤ outside k S c y x ∧ outside k S c y x ≤ b := by
  unfold outside
  rcases chi_cases (good k S c (1/y)) x with h|h <;>
    rw [h] <;> constructor <;> linarith

lemma outside_prod (ha : 0 < a) (b k : ℝ) (S : Finset ℕ) (c : ℕ → ℝ) :
    Integrable (Function.uncurry (outside k S c))
      ((volume.restrict (Set.Ioo a b)).prod (volume.restrict (Set.Ioo 0 1))) := by
  rw [Measure.prod_restrict]
  refine IntegrableOn.of_bound ?_ (outside_joint k S c).aestronglyMeasurable b ?_
  · rw [Measure.prod_prod]
    exact ENNReal.mul_lt_top (by simp [Real.volume_Ioo]) (by simp [Real.volume_Ioo])
  filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with z hz
  obtain ⟨h,g⟩ := outside_bound k S c z.2 (ha.trans hz.1.1).le hz.1.2.le
  simpa only [Function.uncurry_apply_pair,Function.uncurry, Real.norm_eq_abs, abs_of_nonneg h] using g

lemma outside_band (ha : 0 < a) (b k : ℝ) (S : Finset ℕ) (c : ℕ → ℝ) (x : ℝ) :
    Band a b (fun y => outside k S c y x) :=
  Band.pos ((outside_joint k S c).comp (measurable_id.prodMk measurable_const)) b
    fun _ hy => outside_bound _ _ _ _ (ha.trans hy.1).le hy.2.le

lemma outside_at (y k : ℝ) (S : Finset ℕ) (c : ℕ → ℝ) :
    avg 0 1 (outside k S c y) = y * survival k S c (1/y) := by
  unfold outside
  rw [avg_scale,avg_chi _ _ (good_meas ..)]
  rfl

lemma outside_all (ha : 0 < a) (b k : ℝ) (S : Finset ℕ) (c : ℕ → ℝ) :
    Band a b (fun y => y*survival k S c (1/y)) ∧
    Band 0 1 (fun x => avg a b (fun y => outside k S c y x)) ∧
    avg a b (fun y => y*survival k S c (1/y)) =
      avg 0 1 (fun x => avg a b (fun y => outside k S c y x)) := by
  have h := outside_prod ha b k S c
  simp_rw [← outside_at]
  exact ⟨h.integral_prod_left,h.integral_prod_right,integral_integral_swap h⟩

lemma outside_cap (ha : 0 < a) (hab : a ≤ b)
    (_ht : 0 ≤ t) (hu : t ≤ b) (hx : ∀ y ∈ Set.Ioo a b, x ∈ good k S c (1/y) → t < y) :
    avg a b (fun y => outside k S c y x) ≤ b*(b-t) := by
  let s := Set.Ioo t b
  refine le_trans (avg_mono (outside_band ha b k S c x)
    ((Band.chi' a b (show MeasurableSet s from measurableSet_Ioo)).scale b) ?_) ?_
  · intro y hy
    have hb := ha.trans_le hab
    by_cases hc : x ∈ good k S c (1/y)
    · have hs : y ∈ s := ⟨hx y hy hc,hy.2⟩
      rw [chi_pos hs,mul_one];exact (outside_bound _ _ _ _ (ha.trans hy.1).le hy.2.le).2
    rw [outside,chi_out hc,mul_zero]
    rcases chi_cases s y with h|h <;> rw [h] <;> positivity
  rw [avg_scale,avg_chi _ _ measurableSet_Ioo]
  gcongr
  · exact (ha.trans_le hab).le
  refine (measureReal_mono Set.inter_subset_right (by simp [Real.volume_Ioo])).trans ?_
  rw [Real.volume_real_Ioo,max_eq_left (sub_nonneg.mpr hu)]

lemma owner_cost (ha : 0 < a) (hab : a ≤ b) (hv : v ∈ S)
    (h : share k b S c v x ≠ 0) :
    avg a b (fun y => outside k S c y x) + share k b S c v x ≤
      b^2 * chi (good k S c (1/b)) x := by
  have hb := ha.trans_le hab
  obtain ⟨ho,hl,e⟩ := share_some h
  have hd : 0 < distV k c v x := lt_trans (by positivity) hl
  have hg : x ∈ good k S c (1/b) := fun w hw => hl.trans_le (ho w hw).1
  rw [chi_pos hg,mul_one,e]
  have ht : 0 ≤ 1/distV k c v x := by positivity
  have hu : 1/distV k c v x ≤ b := (div_le_iff₀ hd).mpr
    (by simpa [mul_comm] using (div_lt_iff₀ hb).mp hl |>.le)
  refine le_trans (add_le_add (outside_cap ha hab ht hu ?_) le_rfl) ?_
  · intro y hy hy'
    rw [div_lt_iff₀ hd,mul_comm]
    exact (div_lt_iff₀ (ha.trans hy.1)).mp (hy' v hv)
  nlinarith [mul_le_mul_of_nonneg_right hu ht]

lemma outside_cost (ha : 0 < a) (hab : a ≤ b) (k : ℝ) (S : Finset ℕ) (c : ℕ → ℝ) (x : ℝ) :
    avg a b (fun y => outside k S c y x) + ∑ v ∈ S, share k b S c v x ≤
      b^2 * chi (good k S c (1/b)) x := by
  by_cases h : ∀ v ∈ S, share k b S c v x = 0
  · rw [sum_eq_zero h,add_zero]
    by_cases g : x ∈ good k S c (1/b)
    · rw [chi_pos g,mul_one]
      have hu := (ha.trans_le hab).le
      exact (outside_cap ha hab le_rfl hu (fun _ hy _ => ha.trans hy.1)).trans
        (by rw [sub_zero,sq])
    rw [chi_out g,mul_zero]
    refine le_trans (outside_cap ha hab (ha.trans_le hab).le le_rfl ?_) (by simp)
    intro y hy hy'
    exact False.elim (g (fun v hv =>
      (one_div_lt_one_div_of_lt (ha.trans hy.1) hy.2).trans (hy' v hv)))
  push_neg at h
  obtain ⟨v,hv,hh⟩ := h
  rw [sum_eq_single_of_mem v hv]
  · exact owner_cost ha hab hv hh
  intro w hw ne
  by_contra h
  exact ne (own_unique hw hv (share_some h).1 (share_some hh).1)

lemma outside_total (ha : 0 < a) (hab : a ≤ b) (k : ℝ) (S : Finset ℕ) (c : ℕ → ℝ) :
    avg a b (fun y => y*survival k S c (1/y)) + ∑ v ∈ S, turn (share k b S c v) ≤
      b^2 * survival k S c (1/b) := by
  obtain ⟨-,hf,e⟩ := outside_all ha b k S c
  have hg : ∀ i ∈ S, Band 0 1 (share k b S c i) :=
    fun _ _ => avg_share (ha.trans_le hab) ..
  have h := avg_mono (hf.add (Band.sum hg)) ((Band.chi' 0 1
    (good_meas k S c (1/b))).scale (b^2)) (fun x _ => outside_cost ha hab _ _ _ x)
  rw [avg_add hf (Band.sum hg),avg_sum hg,avg_scale,avg_chi _ _ (good_meas ..),← e] at h
  exact h

end Runner
