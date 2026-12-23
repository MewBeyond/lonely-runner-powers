import Orbit.Circle

noncomputable section
open Finset
namespace Runner
open MeasureTheory

def own (k : ℝ) (S : Finset ℕ) (c : ℕ → ℝ) (v : ℕ) : Set ℝ :=
  {x | ∀ w ∈ S, distV k c v x ≤ distV k c w x ∧
    (w < v → distV k c v x < distV k c w x)}

def share (k b : ℝ) (S : Finset ℕ) (c : ℕ → ℝ) (v : ℕ) (x : ℝ) :=
  chi (own k S c v ∩ {t | 1/b < distV k c v t}) x * (1/distV k c v x)^2

variable {k b x y l : ℝ} {S : Finset ℕ} {v w : ℕ} {n : ℤ} {c : ℕ → ℝ}
lemma own_per (k : ℝ) (S : Finset ℕ) (c : ℕ → ℝ) (v : ℕ) (x : ℝ) (n : ℤ) :
    x+n ∈ own k S c v ↔ x ∈ own k S c v := by simp only [own,Set.mem_setOf_eq,distV_per]

lemma own_unique (hv : v ∈ S) (hw : w ∈ S) (h : x ∈ own k S c v) (g : x ∈ own k S c w) :
    v = w := by
  rcases lt_trichotomy v w with a|a|a
  · exact False.elim ((g v hv).2 a |>.not_ge <| (h w hw).1)
  · exact a
  exact False.elim ((h w hw).2 a |>.not_ge <| (g v hv).1)

lemma own_meas (k : ℝ) (S : Finset ℕ) (c : ℕ → ℝ) (v : ℕ) : MeasurableSet (own k S c v) := by
  simp only [own,Set.setOf_forall,Set.setOf_and]
  refine MeasurableSet.iInter (fun w => MeasurableSet.iInter (fun _ =>
    (measurableSet_le (distV_cont k c v).measurable (distV_cont k c w).measurable).inter ?_))
  exact MeasurableSet.iInter (fun _ =>
    measurableSet_lt (distV_cont k c v).measurable (distV_cont k c w).measurable)

lemma share_meas (k b : ℝ) (S : Finset ℕ) (c : ℕ → ℝ) (v : ℕ) :
    Measurable (share k b S c v) :=
  (chi_meas ((own_meas ..).inter
    (measurableSet_lt measurable_const (distV_cont _ _ _).measurable))).mul
      ((measurable_const.div (distV_cont _ _ _).measurable).pow_const _)

lemma share_per (k b : ℝ) (S : Finset ℕ) (c : ℕ → ℝ) (v : ℕ) :
    Function.Periodic (share k b S c v) 1 := by
  intro x
  have a := own_per k S c v x 1
  have e := distV_per k c v x 1
  simp only [Int.cast_one] at a e
  classical
  simp only [share,chi,Set.indicator,Set.mem_inter_iff,a,Set.mem_setOf_eq,e]

lemma share_nn (k b : ℝ) (S : Finset ℕ) (c : ℕ → ℝ) (v : ℕ) (x : ℝ) :
    0 ≤ share k b S c v x := by
  unfold share
  rcases chi_cases (own k S c v ∩ {t | 1/b < distV k c v t}) x with h|h <;>
    rw [h] <;> positivity

lemma share_some (h : share k b S c v x ≠ 0) :
    x ∈ own k S c v ∧ 1/b < distV k c v x ∧ share k b S c v x = (1/distV k c v x)^2 := by
  by_cases e : x ∈ own k S c v ∩ {t | 1/b < distV k c v t}
  · exact ⟨e.1,e.2,by rw [share,chi_pos e,one_mul]⟩
  exact False.elim (h (by rw [share,chi_out e,zero_mul]))

lemma share_le (hb : 0 < b) (k : ℝ) (S : Finset ℕ) (c : ℕ → ℝ) (v : ℕ) (x : ℝ) :
    share k b S c v x ≤ b^2 := by
  by_cases h : share k b S c v x = 0
  · rw [h]; positivity
  obtain ⟨-,hl,e⟩ := share_some h
  have hd : 0 < distV k c v x := lt_trans (by positivity) hl
  rw [e]
  gcongr
  exact (div_le_iff₀ hd).mpr (by simpa [mul_comm] using (div_lt_iff₀ hb).mp hl |>.le)

end Runner
