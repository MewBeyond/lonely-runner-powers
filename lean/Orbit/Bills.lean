import Orbit.Labels
import Orbit.Sifting

noncomputable section
open Finset
namespace Runner
open MeasureTheory

namespace Pane
variable {W : Pane} {z y a b : ℝ}
def bill (W : Pane) (z y : ℝ) := chi (Set.Icc W.F W.A) (z*y) * (z*y-W.C)
def clip (W : Pane) (e y : ℝ) :=
  chi (Set.Icc W.F W.A) y * min 1 ((y-W.F)/(W.len*e))

lemma bill_in (h : z*y ∈ Set.Icc W.F W.A) : W.bill z y = z*y-W.C := by
  rw [bill,chi_pos h,one_mul]
lemma bill_out (h : z*y ∉ Set.Icc W.F W.A) : W.bill z y = 0 := by
  rw [bill,chi_out h,zero_mul]

lemma Proper.bill_bounds (hw : W.Proper) (z y : ℝ) : 0 ≤ W.bill z y ∧ W.bill z y ≤ W.A := by
  by_cases h : z*y ∈ Set.Icc W.F W.A
  · rw [bill_in h]
    exact ⟨sub_nonneg.mpr (hw.flo.trans h.1),(sub_le_self _ hw.nn).trans h.2⟩
  rw [bill_out h]
  exact ⟨le_rfl,hw.upper.le⟩

lemma Proper.bill_band (hw : W.Proper) (a b z : ℝ) : Band a b (W.bill z) := by
  refine Band.pos ?_ W.A fun _ _ => hw.bill_bounds ..
  exact ((chi_meas measurableSet_Icc).comp (measurable_const.mul measurable_id)).mul
    ((measurable_const.mul measurable_id).sub measurable_const)

lemma Proper.clip_bounds {e : ℝ} (hw : W.Proper) (he : 0 < e) (y : ℝ) :
    0 ≤ W.clip e y ∧ W.clip e y ≤ 1 := by
  unfold clip
  by_cases h : y ∈ Set.Icc W.F W.A
  · rw [chi_pos h,one_mul]
    exact ⟨le_min zero_le_one (div_nonneg (sub_nonneg.mpr h.1) (mul_pos hw.width he).le),
      min_le_left ..⟩
  rw [chi_out h,zero_mul]
  exact ⟨le_rfl,zero_le_one⟩

lemma Proper.clip_band {e : ℝ} (hw : W.Proper) (he : 0 < e) (a b : ℝ) :
    Band a b (W.clip e) := by
  refine Band.pos ?_ 1 fun _ _ => hw.clip_bounds he _
  exact (chi_meas measurableSet_Icc).mul (measurable_const.min
    ((measurable_id.sub measurable_const).div_const _))

lemma Proper.clip_small {e : ℝ} (hw : W.Proper) (he : 0 < e) (hy : y ∈ Set.Icc W.F W.A) :
    W.len * (e*W.clip e y) ≤ y-W.F := by
  rw [clip,chi_pos hy,one_mul,← mul_assoc,mul_comm]
  exact (le_div_iff₀ (mul_pos hw.width he)).mp (min_le_right ..)

end Pane

def bank (k a : ℝ) (c : ℕ → ℝ) (v w : ℕ) : Finset ℤ :=
  (insert 1 (Finset.Icc ⌊-twist c v w⌋ ⌈peak k v w/a-twist c v w⌉)).filter
    (fun j => 0 < label c v w j)
def fare (k h : ℝ) (c : ℕ → ℝ) (v w : ℕ) (j : ℤ) (y : ℝ) :=
  (pane k h v w).bill (label c v w j) y / (co v w*co w v)

def quoteAt (k h : ℝ) (c : ℕ → ℝ) (v w n : ℕ) (j : ℤ) (y : ℝ) :=
  bit (meets (red v w) (red w v) j n) *
    ((pane k h v w).bill (label c v w j) y / pitch v w)

def priceAt (k h a : ℝ) (c : ℕ → ℝ) (v w n : ℕ) (y : ℝ) :=
  ∑ j ∈ bank k a c v w, quoteAt k h c v w n j y

def rate (k h a : ℝ) (c : ℕ → ℝ) (v w : ℕ) (y : ℝ) :=
  ∑ j ∈ bank k a c v w, fare k h c v w j y

variable {k h x y a : ℝ} {c : ℕ → ℝ} {v w n : ℕ} {j m : ℤ}
lemma bank_pos (h : j ∈ bank k a c v w) : 0 < label c v w j := (mem_filter.mp h).2
@[simp] lemma label_zero (v w : ℕ) (j : ℤ) : label 0 v w j = j := by simp [label,twist]
lemma bank_first (k a : ℝ) (v w : ℕ) : (1:ℤ) ∈ bank k a 0 v w := by
  simp [bank]

lemma bank_mem (ha : 0 < a) (hy : a < y) (hl : 0 < label c v w j)
    (hr : label c v w j * y ≤ peak k v w) : j ∈ bank k a c v w := by
  refine mem_filter.mpr ⟨mem_insert_of_mem (mem_Icc.mpr ⟨?_,?_⟩),hl⟩
  · exact Int.floor_le_floor (by linarith [show 0 < (j:ℝ)+twist c v w from hl] :
      -twist c v w ≤ (j:ℝ)) |>.trans (by simp)
  have hh := (le_div_iff₀ ha).mpr ((mul_le_mul_of_nonneg_left hy.le hl.le).trans hr)
  exact (show j ≤ ⌈(j:ℝ)⌉ by simp).trans (Int.ceil_le_ceil (by unfold label at hh;linarith :
    (j:ℝ) ≤ peak k v w/a-twist c v w))

lemma quote_nn (hk : 0 < k) (hh : 0 < h) (hv : 0 < v) (hw : 0 < w)
    (c : ℕ → ℝ) (n : ℕ) (j : ℤ) (y : ℝ) : 0 ≤ quoteAt k h c v w n j y :=
  mul_nonneg (bit_nn _) (div_nonneg ((pane_proper hk hh hv hw).bill_bounds ..).1
    (by positivity))

lemma price_nn (hk : 0 < k) (hh : 0 < h) (hv : 0 < v) (hw : 0 < w)
    (a : ℝ) (c : ℕ → ℝ) (n : ℕ) (y : ℝ) : 0 ≤ priceAt k h a c v w n y :=
  sum_nonneg fun _ _ => quote_nn hk hh hv hw ..

lemma quote_sum (hv : 0 < v) (k h : ℝ) (c : ℕ → ℝ) (w : ℕ) (j : ℤ) (y : ℝ) :
    ∑ n ∈ range v, quoteAt k h c v w n j y = fare k h c v w j y := by
  unfold quoteAt fare
  rw [← sum_mul,sum_meets (red_pos hv w) (red_cop hv w) (red_dvd v w),pitch_eq]
  change ((v:ℝ)/co v w)*_ = _
  rw [div_mul_div_comm,mul_left_comm (co v w) (v:ℝ),mul_div_mul_left _ _ (Nat.cast_pos.mpr hv).ne']

lemma price_sum (hv : 0 < v) (k h a : ℝ) (c : ℕ → ℝ) (w : ℕ) (y : ℝ) :
    ∑ n ∈ range v, priceAt k h a c v w n y = rate k h a c v w y := by
  unfold priceAt rate
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => quote_sum hv ..

lemma rate_band (hk : 0 < k) (hh : 0 < h) (hv : 0 < v) (hw : 0 < w)
    (a : ℝ) (c : ℕ → ℝ) (l u : ℝ) : Band l u (rate k h a c v w) := by
  refine Band.sum (s:=bank k a c v w) (F:=fare k h c v w) (fun j _ => ?_)
  exact Integrable.div_const ((pane_proper hk hh hv hw).bill_band l u (label c v w j)) _

lemma rate_nn (hk : 0 < k) (hh : 0 < h) (hv : 0 < v) (hw : 0 < w)
    (a : ℝ) (c : ℕ → ℝ) (y : ℝ) : 0 ≤ rate k h a c v w y := by
  rw [← price_sum hv]
  exact sum_nonneg fun _ _ => price_nn hk hh hv hw ..

lemma step_paid (hk : 0 < k) (hh : 0 < h) (hv : 0 < v) (hw : 0 < w) (hne : v ≠ w)
    (ha : 0 < a) (hy : a < y) (ht : StepAt k h c v w n m y x) :
    y*(x-(node c v n+inner k h v y)) ≤ priceAt k h a c v w n y := by
  let j := gapId v w n m
  have hy' := ha.trans hy
  have h1 := gap_restrict hk hv hw hy' ht
  have h2 : 0 < label c v w j * y := (floor_pos hk hv hw hne h).trans_le h1.1
  have hj := bank_mem ha hy (pos_of_mul_pos_left h2 hy'.le) h1.2 (c:=c) (j:=j)
  refine le_trans ?_ (single_le_sum (f:=fun i => quoteAt k h c v w n i y)
    (fun _ _ => quote_nn hk hh hv hw ..) hj)
  have hc : meets (red v w) (red w v) j n :=
    ⟨m,by dsimp [j,gapId];ring⟩
  change _ ≤ quoteAt k h c v w n j y
  rw [quoteAt,bit_on hc,one_mul,Pane.bill_in h1,
    le_div_iff₀ (by exact_mod_cast pitch_pos hv hw : (0:ℝ) < pitch v w),
    ← span_core hv hw hy',mul_comm _ (pitch v w:ℝ),← mul_assoc]
  gcongr
  obtain ⟨-,-,-,-,bound⟩ := ht
  exact bound

end Runner
