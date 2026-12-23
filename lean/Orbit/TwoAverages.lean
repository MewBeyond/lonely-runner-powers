import Orbit.Tolerance

noncomputable section
open Finset
namespace Runner

abbrev Sample := ℝ × ℝ
def scan (η T : ℝ) (f : Sample → ℝ) :=
  slide η T (fun s => avg 0 1 (fun t => f (s,t)))

variable {f g : Sample → ℝ} {η T : ℝ}

lemma Tame.by_time (h : Tame f) (s : ℝ) : Tame (fun t => f (s,t)) :=
  h.comp (u:=fun t => (s,t)) (by fun_prop)

lemma Tame.time_mean (h : Tame f) : Tame (fun s => avg 0 1 (fun t => f (s,t))) :=
  Tame.integrate (F:=fun s t => f (s,t)) h _ _

lemma scan_add (hf : Tame f) (hg : Tame g) (η T : ℝ) :
    scan η T (fun p => f p+g p) = scan η T f + scan η T g := by
  unfold scan slide
  simp_rw [fun s => avg_add ((hf.by_time s).band 0 1) ((hg.by_time s).band 0 1)]
  rw [avg_add (hf.time_mean.band ..) (hg.time_mean.band ..),add_div]

lemma scan_sub (hf : Tame f) (hg : Tame g) (η T : ℝ) :
    scan η T (fun p => f p-g p) = scan η T f - scan η T g := by
  unfold scan slide
  simp_rw [fun s => avg_sub ((hf.by_time s).band 0 1) ((hg.by_time s).band 0 1)]
  rw [avg_sub (hf.time_mean.band ..) (hg.time_mean.band ..),sub_div]

lemma scan_scale (η T c : ℝ) (f : Sample → ℝ) :
    scan η T (fun p => c*f p) = c*scan η T f := by
  unfold scan slide
  simp only [avg_scale,mul_div_assoc]

lemma scan_sum {ι : Type*} {S : Finset ι} {F : ι → Sample → ℝ}
    (h : ∀ i ∈ S, Tame (F i)) (η T : ℝ) :
    scan η T (fun p => ∑ i ∈ S, F i p) = ∑ i ∈ S, scan η T (F i) := by
  unfold scan slide
  have h1 (s : ℝ) (i : ι) (hi : i ∈ S) := ((h i hi).by_time s).band 0 1
  have h2 (i : ι) (hi : i ∈ S) := (h i hi).time_mean.band T (stopAt η T)
  simp_rw [fun s => avg_sum (h1 s),avg_sum h2,sum_div]

lemma Step.mean_free (H : Step η T) {c : ℝ}
    (h : ∀ s, avg 0 1 (fun t => f (s,t)) = c) : scan η T f = c := by
  unfold scan slide
  simp_rw [h,avg_const H.top.le,Step.diff,mul_div_cancel_left₀ _ (mul_pos H.ep H.pos).ne']

lemma Step.scan_const (H : Step η T) (c : ℝ) : scan η T (fun _ => c) = c :=
  H.mean_free (fun _ => by rw [avg_const zero_le_one];ring)

lemma Step.mono (H : Step η T) (hf : Tame f) (hg : Tame g)
    (h : ∀ p : Sample, p.1 ∈ Set.Ioo T (stopAt η T) → p.2 ∈ Set.Ioo (0:ℝ) 1 → f p ≤ g p) :
    scan η T f ≤ scan η T g :=
  div_le_div_of_nonneg_right (avg_mono (hf.time_mean.band ..) (hg.time_mean.band ..)
    fun s hs => avg_mono ((hf.by_time s).band ..) ((hg.by_time s).band ..)
      fun t ht => h (s,t) hs ht) (mul_pos H.ep H.pos).le

end Runner
