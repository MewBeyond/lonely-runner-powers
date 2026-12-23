import Orbit.BandChange

noncomputable section
open Finset
namespace Runner
open MeasureTheory

structure Tame {α : Type*} [MeasurableSpace α] (f : α → ℝ) : Prop where
  meas : Measurable f
  bound : ∃ B : ℝ, ∀ x, |f x| ≤ B

namespace Tame
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {f g : α → ℝ}

lemma comp (hf : Tame f) {u : β → α} (hu : Measurable u) :
    Tame (fun x => f (u x)) :=
  ⟨hf.meas.comp hu,by obtain ⟨B,H⟩ := hf.bound; exact ⟨B,fun x => H _⟩⟩

lemma const (c : ℝ) : Tame (fun _ : α => c) := ⟨measurable_const,|c|,fun _ => le_rfl⟩

lemma add (hf : Tame f) (hg : Tame g) : Tame (fun x => f x + g x) := by
  obtain ⟨B,u⟩ := hf.bound
  obtain ⟨C,v⟩ := hg.bound
  exact ⟨hf.meas.add hg.meas,B+C,fun x => (abs_add_le ..).trans (add_le_add (u x) (v x))⟩

lemma sub (hf : Tame f) (hg : Tame g) : Tame (fun x => f x - g x) := by
  obtain ⟨B,u⟩ := hf.bound
  obtain ⟨C,v⟩ := hg.bound
  exact ⟨hf.meas.sub hg.meas,B+C,fun x => (abs_sub ..).trans (add_le_add (u x) (v x))⟩

lemma mul (hf : Tame f) (hg : Tame g) : Tame (fun x => f x * g x) := by
  obtain ⟨B,u⟩ := hf.bound
  obtain ⟨C,v⟩ := hg.bound
  exact ⟨hf.meas.mul hg.meas,B*C,fun x => by
    rw [abs_mul];exact mul_le_mul (u x) (v x) (abs_nonneg _) ((abs_nonneg _).trans (u x))⟩

lemma scale (hf : Tame f) (c : ℝ) : Tame (fun x => c * f x) := (const c).mul hf

lemma div (hf : Tame f) (c : ℝ) : Tame (fun x => f x / c) := by
  simp only [div_eq_mul_inv]
  exact hf.mul (const _)

lemma absval (hf : Tame f) : Tame (fun x => |f x|) := by
  obtain ⟨B,u⟩ := hf.bound
  exact ⟨continuous_abs.measurable.comp hf.meas,B,fun x => by simpa using u x⟩

lemma of_chi {s : Set ℝ} (hs : MeasurableSet s) : Tame (chi s) :=
  ⟨chi_meas hs,1,fun x => by rcases chi_cases s x with h|h <;> simp [h]⟩

lemma sum {ι : Type*} {s : Finset ι} {F : ι → α → ℝ}
    (h : ∀ i ∈ s, Tame (F i)) : Tame (fun x => ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const (α:=α) 0)
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j g => h j (mem_insert_of_mem g))

lemma band {f : ℝ → ℝ} (hf : Tame f) (a b : ℝ) : Band a b f := by
  obtain ⟨B,u⟩ := hf.bound
  exact Band.bound hf.meas B (fun x _ => u x)

lemma left {F : α → β → ℝ} (hf : Tame (Function.uncurry F)) (a : α) :
    Tame (F a) := hf.comp (u:=fun x => (a,x)) (by fun_prop)

lemma right {F : α → β → ℝ} (hf : Tame (Function.uncurry F)) (b : β) :
    Tame (fun x => F x b) := hf.comp (u:=fun x => (x,b)) (by fun_prop)

lemma integrate {F : α → ℝ → ℝ} (hf : Tame (Function.uncurry F)) (a b : ℝ) :
    Tame (fun x => avg a b (F x)) := by
  refine ⟨(hf.meas.stronglyMeasurable.integral_prod_right
    (ν:=volume.restrict (Set.Ioo a b))).measurable,?_⟩
  obtain ⟨B,u⟩ := hf.bound
  refine ⟨B*volume.real (Set.Ioo a b),fun x => ?_⟩
  rw [← Real.norm_eq_abs]
  exact norm_setIntegral_le_of_norm_le_const (by simp [Real.volume_Ioo])
    fun y _ => by rw [Real.norm_eq_abs];exact u (x,y)

end Tame

open MeasureTheory
variable {a b l u c d : ℝ} {f : ℝ → ℝ}

lemma avg_swap {F : ℝ → ℝ → ℝ} (hF : Tame (Function.uncurry F)) (a b l u : ℝ) :
    avg a b (fun x => avg l u (F x)) = avg l u (fun y => avg a b fun x => F x y) := by
  haveI : IsFiniteMeasure (volume.restrict (Set.Ioo a b)) :=
    ⟨by simp [Real.volume_Ioo]⟩
  haveI : IsFiniteMeasure (volume.restrict (Set.Ioo l u)) :=
    ⟨by simp [Real.volume_Ioo]⟩
  apply integral_integral_swap
  obtain ⟨B,h⟩ := hF.bound
  exact Integrable.of_bound hF.meas.aestronglyMeasurable B
    (Filter.Eventually.of_forall fun p => by rw [Real.norm_eq_abs];exact h p)

lemma avg_error (h : a ≤ b) (hf : Band a b f)
    (g : ∀ x ∈ Set.Ioo a b, |f x-c| ≤ d) :
    |avg a b f - (b-a)*c| ≤ (b-a)*d := by
  have hu := avg_const_le h hf (c+d) (fun x hx => by linarith [(abs_le.mp (g x hx)).2])
  have hl := avg_ge_const h hf (c-d) (fun x hx => by linarith [(abs_le.mp (g x hx)).1])
  rw [abs_le]
  constructor <;> linarith

lemma avg_translate (h : a ≤ b) (c : ℝ) (f : ℝ → ℝ) :
    avg a b (fun x => f (c+x)) = avg (c+a) (c+b) f := by
  rw [avg_eq h,avg_eq (by linarith),intervalIntegral.integral_comp_add_left]

lemma turn_translate (hf : Function.Periodic f 1) (c : ℝ) :
    avg 0 1 (fun x => f (c+x)) = avg 0 1 f := by
  rw [avg_translate zero_le_one,add_zero]
  exact (turn_period hf c).symm

lemma turn_subtract (hf : Function.Periodic f 1) (c : ℝ) :
    avg 0 1 (fun x => f (x-c)) = avg 0 1 f := by
  simpa only [sub_eq_neg_add] using turn_translate hf (-c)

end Runner
