import Orbit.Colors
import Orbit.Tame

noncomputable section
open Finset
namespace Runner
namespace Trio

def mean (f : ℝ → ℝ) := avg 0 1 f

/-- A bounded measurable function with its one-period integral. -/
structure Reads (f : ℝ → ℝ) (x : ℝ) : Prop where
  ok : Tame f
  at_mean : mean f = x

variable {x y : ℝ} {f g : ℝ → ℝ}

lemma read (h : Tame f) : Reads f (mean f) := ⟨h,rfl⟩

lemma Reads.replace (hf : Reads f x) (e : x=y) : Reads f y :=
  ⟨hf.ok,hf.at_mean.trans e⟩

lemma Reads.change (hf : Reads f x) (hg : ∀ t, f t=g t) : Reads g x := funext hg ▸ hf

lemma Reads.add (hf : Reads f x) (hg : Reads g y) :
    Reads (fun t => f t+g t) (x+y) :=
  ⟨hf.ok.add hg.ok,(avg_add (hf.ok.band ..) (hg.ok.band ..)).trans
    (congrArg₂ (·+·) hf.at_mean hg.at_mean)⟩

lemma Reads.sub (hf : Reads f x) (hg : Reads g y) :
    Reads (fun t => f t-g t) (x-y) :=
  ⟨hf.ok.sub hg.ok,(avg_sub (hf.ok.band ..) (hg.ok.band ..)).trans
    (congrArg₂ (·-·) hf.at_mean hg.at_mean)⟩

lemma Reads.scale (hf : Reads f x) (c : ℝ) :
    Reads (fun t => c*f t) (c*x) :=
  ⟨hf.ok.scale c,(avg_scale ..).trans (congrArg (c*·) hf.at_mean)⟩

lemma Reads.times (hf : Reads f x) (c : ℝ) :
    Reads (fun t => f t*c) (x*c) := by
  simpa only [mul_comm c] using hf.scale c

lemma Reads.div (hf : Reads f x) (c : ℝ) :
    Reads (fun t => f t/c) (x/c) := by
  simpa only [div_eq_mul_inv] using hf.times c⁻¹

lemma Reads.const (c : ℝ) : Reads (fun _ => c) c :=
  ⟨Tame.const _,by simp [mean,avg_const zero_le_one]⟩

lemma Reads.sum {ι : Type*} {I : Finset ι} {F : ι → ℝ → ℝ} {a : ι → ℝ}
    (h : ∀ i ∈ I, Reads (F i) (a i)) :
    Reads (fun t => ∑ i ∈ I, F i t) (∑ i ∈ I, a i) :=
  ⟨Tame.sum (fun i hi => (h i hi).ok),
    (avg_sum (F:=F) (fun i hi => (h i hi).ok.band ..)).trans
      (sum_congr rfl fun i hi => (h i hi).at_mean)⟩

lemma Reads.le (hf : Reads f x) (hg : Reads g y) (h : ∀ t, f t ≤ g t) : x ≤ y := by
  rw [← hf.at_mean,← hg.at_mean]
  exact avg_mono (hf.ok.band ..) (hg.ok.band ..) (fun t _ => h t)

lemma Reads.nn (hf : Reads f x) (h : ∀ t, 0 ≤ f t) : 0 ≤ x :=
  (Reads.const 0).le hf h

lemma Reads.translate (hf : Reads f x) (hp : Function.Periodic f 1) (s : ℝ) :
    Reads (fun t => f (t+s)) x :=
  ⟨hf.ok.comp (u:=fun t => t+s) (by fun_prop),
    by simpa only [add_comm] using (turn_translate hp s).trans hf.at_mean⟩

end Trio
end Runner
