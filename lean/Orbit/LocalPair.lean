import Orbit.GridCovariance

noncomputable section
open Finset
namespace Runner
namespace Trio

def Clocked (v : ℕ) (C : ℝ) (f : Signal) : Prop := ∃ F, Local C F ∧ f = clock v F

variable {C D r : ℝ} {v w : ℕ} {F G f g : Signal}

lemma Clocked.ok (h : Clocked v C f) : Tame f := by
  obtain ⟨F,h,rfl⟩ := h
  exact h.clock_ok _

lemma Clocked.looser (h : Clocked v C f) (hc : C ≤ D) : Clocked v D f := by
  obtain ⟨F,h,rfl⟩ := h
  exact ⟨F,h.looser hc,rfl⟩

lemma Clocked.nn (h : Clocked v C f) (x : ℝ) : 0 ≤ f x := by
  obtain ⟨F,h,rfl⟩ := h
  exact h.nn _

lemma Clocked.per (h : Clocked v C f) : Function.Periodic f 1 := by
  obtain ⟨F,h,rfl⟩ := h
  exact clock_per h.per _

lemma Clocked.bound (h : Clocked v C f) (g' : Clocked w D g) (hv : 0 < v) (hw : 0 < w) :
    |correlate f g - mean f * mean g| ≤ 24*C*mean g / red w v := by
  obtain ⟨F,h,rfl⟩ := h
  obtain ⟨G,h',rfl⟩ := g'
  rw [mean_clock h.ok h.per hv,mean_clock h'.ok h'.per hw]
  exact grid_covariance h h' hv hw

lemma covariance (hv : 0 < v) (hw : 0 < w)
    (h : Clocked v C f) (g' : Clocked w C g) (hc : 0 ≤ C)
    (hf : mean f ≤ r) (hg : mean g ≤ r) :
    |correlate f g - mean f * mean g| ≤ (24*C*r)*(1/(high v w:ℝ)) := by
  rw [← div_eq_mul_one_div,high]
  rcases max_choice (red v w) (red w v) with he|he
  · rw [he,correlate_symm,mul_comm (mean f)]
    exact (g'.bound h hw hv).trans (by gcongr)
  rw [he]
  exact (h.bound g' hv hw).trans (by gcongr)

lemma Local.product (h : Local C F) (g : Local D G) :
    Local (C+D) (fun t => F t*G t) := by
  refine ⟨h.ok.mul g.ok,h.per.mul g.per,fun t => ?_,?_⟩
  · rcases h.binary t with a|a <;> rcases g.binary t with b|b <;> simp [a,b]
  intro δ hd
  obtain ⟨A,a,b⟩ := h.layer _ hd
  obtain ⟨B,c,d⟩ := g.layer _ hd
  refine ⟨fun x => A x + B x,⟨a.ok.add c.ok,a.per.add c.per,
    fun x => add_nonneg (a.nn x) (c.nn x),?_,?_⟩,?_⟩
  · rw [((read a.ok).add (read c.ok)).at_mean];linarith only [a.avg,c.avg]
  · intro n hn e x
    unfold gridSum
    rw [sum_add_distrib]
    exact (add_le_add (a.grid n hn e x) (c.grid n hn e x)).trans_eq (by ring)
  intro x y ht he
  by_cases hu : F x=F y
  · exact le_add_of_nonneg_of_le (a.nn x) (d x y ht fun hv => he (congrArg₂ (·*·) hu hv))
  exact le_add_of_le_of_nonneg (b x y ht hu) (c.nn x)

end Trio
end Runner
