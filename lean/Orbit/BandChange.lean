import Orbit.PassRate

noncomputable section
open Finset
namespace Runner
open MeasureTheory

variable {a b c d l u z : ℝ} {f g : ℝ → ℝ} {s : Set ℝ}

lemma avg_eq (h : a ≤ b) (f : ℝ → ℝ) : avg a b f = ∫ x in a..b, f x :=
  oo_integral h f
lemma avg_id (h : a ≤ b) : avg a b (fun x => x) = (b^2-a^2)/2 := by
  rw [avg_eq h,integral_id]
lemma avg_line (h : a ≤ b) (c : ℝ) :
    avg a b (fun y => y-c) = (b-a)*(b+a-2*c)/2 := by
  rw [avg_sub (f:=fun x => x) (Band.cont continuous_id ..) (Band.const ..),avg_const h]
  rw [avg_id h];ring

lemma avg_dilate (h : a ≤ b) (hz : 0 < z) (f : ℝ → ℝ) :
    avg a b (fun x => f (z*x)) = (1/z)*avg (z*a) (z*b) f := by
  rw [avg_eq h,avg_eq (mul_le_mul_of_nonneg_left h hz.le),
    intervalIntegral.integral_comp_mul_left f hz.ne',smul_eq_mul,one_div]

lemma chi_prod (s : Set ℝ) (f : ℝ → ℝ) :
    (fun x => chi s x * f x) = s.indicator f := by
  ext x
  by_cases h : x ∈ s
  · rw [chi_pos h,one_mul,Set.indicator_of_mem h]
  rw [chi_out h,zero_mul,Set.indicator_of_notMem h]

lemma avg_cross (a b l u : ℝ) (f : ℝ → ℝ) :
    avg a b (fun x => chi (Set.Icc l u) x * f x) =
    avg l u (fun x => chi (Set.Ioo a b) x * f x) := by
  rw [chi_prod,chi_prod,avg,avg,setIntegral_congr_set
    (Ioo_ae_eq_Icc (a:=l) (b:=u)),setIntegral_indicator measurableSet_Icc,
    setIntegral_indicator measurableSet_Ioo,Set.inter_comm]

lemma avg_crop (a b l u : ℝ) (f : ℝ → ℝ) :
    avg a b (fun x => chi (Set.Icc l u) x * f x) = avg (max l a) (min u b) f := by
  rw [avg_cross,chi_prod,avg,setIntegral_indicator measurableSet_Ioo,Set.Ioo_inter_Ioo]
  rfl

lemma Band.restrict (hf : Band a b f) (hs : MeasurableSet s) :
    Band a b (fun x => chi s x * f x) := by
  rw [chi_prod];exact IntegrableOn.indicator hf hs

lemma Band.ratio (hf : Band a b f) (c : ℝ) :
    Band a b (fun y => f y/c) := Integrable.div_const hf c

lemma avg_div (a b : ℝ) (f : ℝ → ℝ) (c : ℝ) :
    avg a b (fun y => f y / c) = avg a b f / c := by
  simp only [div_eq_mul_inv,avg,integral_mul_const]

lemma avg_mul (a b : ℝ) (f : ℝ → ℝ) (c : ℝ) :
    avg a b (fun y => f y * c) = avg a b f * c := integral_mul_const _ _

lemma avg_zero (h : b ≤ a) (f : ℝ → ℝ) : avg a b f = 0 := by
  simp [avg,Set.Ioo_eq_empty_of_le h]

lemma avg_const_le (h : a ≤ b) (hf : Band a b f) (c : ℝ)
    (hc : ∀ x ∈ Set.Ioo a b, f x ≤ c) : avg a b f ≤ (b-a)*c := by
  rw [← avg_const h];exact avg_mono hf (Band.const ..) hc

lemma avg_ge_const (h : a ≤ b) (hf : Band a b f) (c : ℝ)
    (hc : ∀ x ∈ Set.Ioo a b, c ≤ f x) : (b-a)*c ≤ avg a b f := by
  rw [← avg_const h];exact avg_mono (Band.const ..) hf hc

end Runner
