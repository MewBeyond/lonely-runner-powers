import Orbit.Coordinates

noncomputable section
open Finset
namespace Runner
open MeasureTheory

def area (s : Set ℝ) := volume.real (Set.Ioo 0 1 ∩ s)
def turn (f : ℝ → ℝ) := ∫ t in Set.Ioo (0:ℝ) 1, f t
def chi (s : Set ℝ) (t : ℝ) := s.indicator (fun _ => (1:ℝ)) t

variable {s t : Set ℝ} {a b : ℝ}
lemma area_nn (s : Set ℝ) : 0 ≤ area s := measureReal_nonneg

@[simp] lemma area_empty : area ∅ = 0 := by simp [area]
@[simp] lemma area_all : area Set.univ = 1 := by simp [area, Real.volume_real_Ioo]

lemma area_le_one (s : Set ℝ) : area s ≤ 1 := by
  rw [← area_all]
  exact measureReal_mono (Set.inter_subset_inter_right _ (Set.subset_univ _))
    (by simp)

lemma area_mono (h : s ⊆ t) : area s ≤ area t := by
  unfold area
  exact measureReal_mono (Set.inter_subset_inter_right _ h)
    (ne_of_lt (lt_of_le_of_lt (measure_mono Set.inter_subset_left) (by simp [Real.volume_Ioo])))

lemma area_union (s t : Set ℝ) : area (s ∪ t) ≤ area s + area t := by
  unfold area
  rw [Set.inter_union_distrib_left]
  exact measureReal_union_le _ _

lemma area_biUnion {ι : Type*} (I : Finset ι) (s : ι → Set ℝ) :
    area (⋃ i ∈ I, s i) ≤ ∑ i ∈ I, area (s i) := by
  unfold area
  simp only [Set.inter_iUnion]
  exact measureReal_biUnion_finset_le I (fun i => Set.Ioo 0 1 ∩ s i)

lemma area_cover {ι : Type*} {s : Set ℝ} {I : Finset ι} {f : ι → Set ℝ} {b : ι → ℝ}
    (h : ∀ r ∈ s, ∃ i ∈ I, r ∈ f i) (hc : ∀ i ∈ I, area (f i) ≤ b i) :
    area s ≤ ∑ i ∈ I, b i := by
  have a : s ⊆ ⋃ i ∈ I, f i := by
    intro r hr
    obtain ⟨i,hi,h0⟩ := h r hr
    exact Set.mem_iUnion₂.mpr ⟨i,hi,h0⟩
  exact (area_mono a).trans ((area_biUnion ..).trans (sum_le_sum hc))

lemma oo_integral {a b : ℝ} (h : a ≤ b) (f : ℝ → ℝ) :
    (∫ t in Set.Ioo a b, f t) = ∫ t in a..b, f t := by
  rw [intervalIntegral.integral_of_le h,setIntegral_congr_set Ioo_ae_eq_Ioc]

lemma turn_eq (f : ℝ → ℝ) : turn f = ∫ t in (0:ℝ)..1, f t :=
  oo_integral zero_le_one _

lemma turn_period {f : ℝ → ℝ} (hf : Function.Periodic f 1) (r : ℝ) :
    turn f = ∫ t in Set.Ioo r (r+1), f t := by
  rw [turn_eq,oo_integral (by linarith)]
  simpa using hf.intervalIntegral_add_eq 0 r

lemma chi_pos {r : ℝ} (hr : r ∈ s) : chi s r = 1 := Set.indicator_of_mem hr _
lemma chi_out {r : ℝ} (hr : r ∉ s) : chi s r = 0 := Set.indicator_of_notMem hr _
lemma chi_cases (s : Set ℝ) (r : ℝ) : chi s r = 0 ∨ chi s r = 1 := by
  by_cases hr : r ∈ s
  · exact .inr (chi_pos hr)
  exact .inl (chi_out hr)

lemma chi_meas (h : MeasurableSet s) : Measurable (chi s) :=
  measurable_const.indicator h

lemma area_turn (h : MeasurableSet s) : area s = turn (chi s) := by
  unfold area turn chi
  rw [setIntegral_indicator h,setIntegral_const]
  simp [smul_eq_mul]

lemma area_interval (h : MeasurableSet s) (hp : Function.Periodic (chi s) 1) (a : ℝ) :
    area s = volume.real (Set.Ioo a (a+1) ∩ s) := by
  rw [area_turn h, turn_period hp a]
  unfold chi
  rw [setIntegral_indicator h,setIntegral_const]
  simp [smul_eq_mul]

end Runner
