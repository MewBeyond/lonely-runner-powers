import Orbit.Ownership

noncomputable section
open Finset
namespace Runner
open MeasureTheory

def Band (a b : ℝ) (f : ℝ → ℝ) := IntegrableOn f (Set.Ioo a b) volume
def avg (a b : ℝ) (f : ℝ → ℝ) := ∫ t in Set.Ioo a b, f t

variable {a b c d : ℝ} {f g : ℝ → ℝ}

lemma Band.bound (hf : Measurable f) (K : ℝ)
    (h : ∀ x ∈ Set.Ioo a b, |f x| ≤ K) : Band a b f := by
  refine IntegrableOn.of_bound (by simp [Real.volume_Ioo]) hf.aestronglyMeasurable K ?_
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with x hx
  simpa only [Real.norm_eq_abs] using h x hx

lemma Band.pos (hf : Measurable f) (K : ℝ)
    (h : ∀ x ∈ Set.Ioo a b, 0 ≤ f x ∧ f x ≤ K) : Band a b f :=
  Band.bound hf K fun x hx => by rw [abs_of_nonneg (h x hx).1];exact (h x hx).2

lemma Band.cont (hf : Continuous f) (a b : ℝ) : Band a b f :=
  hf.continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self

lemma Band.const (a b c : ℝ) : Band a b (fun _ => c) := Band.cont continuous_const a b

lemma Band.add (hf : Band a b f) (hg : Band a b g) :
    Band a b (fun x => f x + g x) := Integrable.add hf hg

lemma Band.sub (hf : Band a b f) (hg : Band a b g) :
    Band a b (fun x => f x - g x) := Integrable.sub hf hg

lemma Band.scale (hf : Band a b f) (c : ℝ) :
    Band a b (fun x => c * f x) := Integrable.const_mul hf c

lemma Band.shrink (hf : Band a b f) (h : a ≤ c) (j : d ≤ b) :
    Band c d f := IntegrableOn.mono_set hf (Set.Ioo_subset_Ioo h j)

lemma Band.sum {ι : Type*} {s : Finset ι} {F : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Band a b (F i)) :
    Band a b (fun x => ∑ i ∈ s, F i x) := integrable_finset_sum _ hf

lemma avg_sum {ι : Type*} {s : Finset ι} {F : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Band a b (F i)) :
    avg a b (fun x => ∑ i ∈ s, F i x) = ∑ i ∈ s, avg a b (F i) :=
  integral_finset_sum s hf

lemma avg_const (h : a ≤ b) (c : ℝ) : avg a b (fun _ => c) = (b-a)*c := by
  rw [avg,setIntegral_const,Real.volume_real_Ioo,max_eq_left (sub_nonneg.mpr h),smul_eq_mul]

lemma avg_add (hf : Band a b f) (hg : Band a b g) :
    avg a b (fun x => f x+g x) = avg a b f + avg a b g :=
  integral_add hf hg

lemma avg_sub (hf : Band a b f) (hg : Band a b g) :
    avg a b (fun x => f x-g x) = avg a b f - avg a b g :=
  integral_sub hf hg

lemma avg_scale (c : ℝ) (f : ℝ → ℝ) :
    avg a b (fun x => c * f x) = c * avg a b f := integral_const_mul c f

lemma avg_nn (h : ∀ x ∈ Set.Ioo a b, 0 ≤ f x) :
    0 ≤ avg a b f := setIntegral_nonneg measurableSet_Ioo h

lemma avg_mono (hf : Band a b f) (hg : Band a b g)
    (h : ∀ x ∈ Set.Ioo a b, f x ≤ g x) : avg a b f ≤ avg a b g :=
  setIntegral_mono_on hf hg measurableSet_Ioo h

lemma avg_congr (h : ∀ x ∈ Set.Ioo a b, f x = g x) : avg a b f = avg a b g :=
  setIntegral_congr_fun measurableSet_Ioo fun x => h x

lemma avg_widen (hf : Band a b f) (h : a ≤ c) (j : d ≤ b)
    (hf' : ∀ x ∈ Set.Ioo a b, 0 ≤ f x) : avg c d f ≤ avg a b f := by
  apply setIntegral_mono_set hf
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with x hx
    exact hf' _ hx
  exact Filter.Eventually.of_forall (Set.Ioo_subset_Ioo h j)

lemma avg_chi (a b : ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    avg a b (chi s) = volume.real (Set.Ioo a b ∩ s) := by
  rw [avg,show chi s = s.indicator (fun _ => (1:ℝ)) from rfl,
    setIntegral_indicator hs,setIntegral_const,smul_eq_mul,mul_one]

lemma Band.chi' (a b : ℝ) {s : Set ℝ} (hs : MeasurableSet s) : Band a b (chi s) :=
  Band.pos (chi_meas hs) 1 fun x _ => by rcases chi_cases s x with h|h <;> simp [h]

lemma avg_share {b : ℝ} (hb : 0 < b) (k : ℝ) (S : Finset ℕ) (c : ℕ → ℝ) (v : ℕ)
    (l u : ℝ) : Band l u (share k b S c v) :=
  Band.pos (share_meas ..) (b^2) fun _ _ => ⟨share_nn ..,share_le hb ..⟩

end Runner
