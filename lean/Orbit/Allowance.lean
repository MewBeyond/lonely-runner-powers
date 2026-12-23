import Orbit.Deficit

noncomputable section
open Finset
namespace Runner

def leak (k h : ℝ) (v w : ℕ) := pace k h v * pace k h w * (1-mask (red v w))
def leaks (k h : ℝ) (S : Finset ℕ) :=
  ∑ v ∈ flexible h S, ∑ w ∈ S.erase v, leak k h v w
def cutFactor (e : ℝ) := e*(1-e/2)/16

variable {k h e b : ℝ} {v w : ℕ} {S : Finset ℕ}

lemma leak_nn (hk : 0 < k) (hh : 0 < h) (v w : ℕ) : 0 ≤ leak k h v w :=
  mul_nonneg (mul_nonneg (pace_nn hk hh _) (pace_nn hk hh _)) (sub_nonneg.mpr (mask_range _).2)

lemma return_eq (hk : 0 < k) (hh : 0 < h) (hv : 0 < v) (hw : 0 < w)
    (ht : cap h v < 1) (e : ℝ) :
    avg (1/2) 1 (returnOne k h e v w) =
      4/45 * (pace k h v * pace k h w) * (e * raiseBy (red v w) * (pane k h v w).fraction e) := by
  have hw' := (pane_proper hk hh hv hw).width
  unfold returnOne Pane.fraction
  rw [avg_scale,avg_scale,← mul_div_cancel_right₀ (avg (1/2) 1 (Pane.clip _ e)) hw'.ne']
  have ha := co_pos hv w
  have hb := cap_pos hh hw
  rw [len_unsat ht]
  unfold pace
  field_simp

lemma gain_lower (ha : 0 < v) (e : ℝ) (he : 0 < e) (hu : e ≤ 1/12)
    {W : Pane} (hw : W.Proper) :
    e*(1-e/2)+cutFactor e*(1-mask v) - (17/16)*(W.tax/2) ≤
      e*raiseBy v*W.fraction e := by
  have hb := raise_gain ha
  have g := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb he.le) (hw.fraction_nn he)
  apply le_trans _ g
  have n : 0 ≤ e*(1+(1-mask v)/16) :=
    mul_nonneg he.le (by linarith [(mask_range v).2])
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hw.fraction_leak he hu) n)
  unfold cutFactor
  have h : 0 ≤ W.tax * mask v := mul_nonneg hw.tax_nn (mask_range _).1
  field_simp
  nlinarith [mul_nonneg he.le h]

lemma cutbound (hk : 0 < k) (hh : 0 < h) (hv : 0 < v) (hw : 0 < w) (hne : v ≠ w)
    (ht : cap h v < 1) (he : 0 < e) (hu : e ≤ 1/12) :
    4/45 * (e*(1-e/2)*(2*loadPair k h v w) + cutFactor e*leak k h v w -
      17/16*paid k h v w) ≤ avg (1/2) 1 (returnOne k h e v w) := by
  rw [return_eq hk hh hv hw ht]
  have hp := mul_nonneg (by norm_num : (0:ℝ) ≤ 4/45)
    (mul_nonneg (pace_nn hk hh v) (pace_nn hk hh w))
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (gain_lower (red_pos hv w) e he hu (pane_proper hk hh hv hw)) hp)
  rw [paid,levy,if_neg hne]
  unfold leak loadPair
  ring

lemma return_band_row (hk : 0 < k) (hh : 0 < h) (he : 0 < e)
    (hv : 0 < v) (hS : PosSet S) (a b : ℝ) : Band a b (rebate k h e S v) :=
  (Band.sum (s:=S.erase v) (F:=returnOne k h e v) (fun w hw =>
    return_band hk hh he hv (hS w (mem_erase.mp hw).2) _ _)).sub (Band.const ..)

lemma Midway.row_gain (M : Midway k h S) (hv : v ∈ S) (ht : cap h v < 1)
    (he : 0 < e) (hu : e ≤ 1/12) :
    4/45 * (cutFactor e*(∑ w ∈ S.erase v, leak k h v w) -
      e^2/4 * pace k h v - 17/16*(∑ w ∈ S, paid k h v w)) ≤
      avg (1/2) 1 (rebate k h e S v) := by
  have hB : ∀ w ∈ S.erase v, Band (1/2) 1 (returnOne k h e v w) :=
    fun w hw => return_band M.kpos M.width he (M.pos v hv) (M.pos w (mem_erase.mp hw).2) _ _
  have g := sum_le_sum (s:=S.erase v) (fun w hw => cutbound M.kpos M.width (M.pos v hv)
    (M.pos w (mem_erase.mp hw).2) (mem_erase.mp hw).1.symm ht he hu)
  rw [← mul_sum,sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,← mul_sum] at g
  unfold rebate
  rw [avg_sub (Band.sum hB) (Band.const ..),avg_sum hB,avg_const (by norm_num)]
  rw [← add_sum_erase _ (paid k h v) hv,paid_self]
  have f := load_row k h S v
  rw [← add_sum_erase _ _ hv, M.total] at f
  have d : dues k h e v = 4/45 * (e*pace k h v) := by unfold dues pace;ring
  rw [d]
  have hc : 0 ≤ (17/16-2*e*(1-e/2))*loadPair k h v v :=
    mul_nonneg (by nlinarith) (load_nn M.kpos M.width ..)
  linarith only [hc,g,congrArg (fun x => e*(1-e/2)*x) f]

lemma Midway.rebate (M : Midway k h S) (he : 0 < e) (hu : e ≤ 1/12) :
    4/45 * (cutFactor e * leaks k h S - e^2/8 - 17/16*blockTax k h S) ≤
      avg (1/2) 1 (totalRebate k h e S) := by
  have hs : flexible h S ⊆ S := filter_subset ..
  unfold totalRebate
  rw [avg_sum (s:=flexible h S) (F:=Runner.rebate k h e S)
    (fun v hv => return_band_row M.kpos M.width he (M.pos v (hs hv)) M.pos _ _)]
  have g := sum_le_sum (s:=flexible h S) (fun v hv => M.row_gain (hs hv)
    (mem_filter.mp hv).2 he hu)
  rw [← mul_sum,sum_sub_distrib,sum_sub_distrib,← mul_sum,← mul_sum,← mul_sum,← leaks,← flow] at g
  have h0 := (flow_mono M.kpos M.width hs).trans_eq M.total
  have hq : (∑ v ∈ flexible h S, ∑ w ∈ S, paid k h v w) ≤ blockTax k h S :=
    sum_le_sum_of_subset_of_nonneg hs (fun v hv _ => sum_nonneg fun w hw =>
      paid_nn M.kpos M.width (M.pos v hv) (M.pos w hw))
  linarith only [g,hq,mul_le_mul_of_nonneg_left h0 (sq_nonneg e)]

lemma Midway.sieve (M : Midway k h S) (hb : 1/2 ≤ b) (hub : b ≤ 1)
    (he : 0 < e) (hu : e ≤ 1/12) :
    cutFactor e * leaks k h S ≤ e^2/8 + 45/4*(margin k S b - blockTax k h S) +
      17/16*blockTax k h S := by
  linarith only [M.rebate he hu,M.saving hb hub he (hu.trans (by norm_num))]
end Runner
