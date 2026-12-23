import Orbit.Tame
import Orbit.WindowBound

noncomputable section
open Finset
namespace Runner
open MeasureTheory

/-- A half-open interval, possibly empty. -/
structure Tile where
  l : ℝ
  r : ℝ
  ord : l ≤ r

namespace Tile
variable (I : Tile)

def len := I.r - I.l
def line := Set.Ico I.l I.r
def periodized : Set ℝ := {t | ∃ j : ℤ, t-j ∈ I.line}
def test := chi I.periodized
def bar := chi I.line
def massAt (v : ℕ) (f : ℕ → ℝ) := I.len*∑ n ∈ range v, f n
def fits (k M : ℝ) (v : ℕ) :=
  -M/(2*k*v) ≤ I.l ∧ I.r ≤ M/(2*k*v)

lemma len_nn : 0 ≤ I.len := sub_nonneg.mpr I.ord

lemma period_meas : MeasurableSet I.periodized := by
  have e : I.periodized = ⋃ j : ℤ, (fun x : ℝ => x-j) ⁻¹' I.line := by
    ext; simp [periodized]
  rw [e]
  exact MeasurableSet.iUnion fun _ => measurableSet_Ico.preimage (by fun_prop)

lemma bar_tame : Tame I.bar := Tame.of_chi measurableSet_Ico
lemma tame : Tame I.test := Tame.of_chi I.period_meas

lemma per : Function.Periodic I.test 1 := by
  intro t
  have e : t+1 ∈ I.periodized ↔ t ∈ I.periodized := by
    constructor
    · rintro ⟨m,g⟩
      exact ⟨m-1,by rw [show t-↑(m-1:ℤ) = t+1-m by push_cast;ring];exact g⟩
    rintro ⟨m,g⟩
    exact ⟨m+1,by rw [show t+1-↑(m+1:ℤ) = t-m by push_cast;ring];exact g⟩
  by_cases h : t ∈ I.periodized
  · exact (chi_pos (e.mpr h)).trans (chi_pos h).symm
  exact (chi_out (mt e.mp h)).trans (chi_out h).symm

lemma test_unit {x : ℝ} (h : I.len ≤ 1) (hx : x ∈ Set.Ioo I.l (I.l+1)) :
    I.test x = I.bar x := by
  have e : x ∈ I.periodized ↔ x ∈ I.line := by
    constructor
    · rintro ⟨j,hj⟩
      obtain ⟨hl,hr⟩ := Set.mem_Ico.mp hj
      have e : j = 0 := by
        unfold len at h
        rcases lt_trichotomy j 0 with g|g|g
        · have : (j:ℝ) ≤ -1 := by exact_mod_cast (show j ≤ -1 by omega)
          linarith [hx.1]
        · exact g
        have : (1:ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j from g)
        linarith [hx.2]
      simpa only [e,Int.cast_zero,sub_zero] using hj
    exact fun h => ⟨0,by simpa using h⟩
  by_cases g : x ∈ I.line
  · exact (chi_pos (e.mpr g)).trans (chi_pos g).symm
  exact (chi_out (mt e.mp g)).trans (chi_out g).symm

lemma localize (h : I.len ≤ 1) {f : ℝ → ℝ} (hf : Function.Periodic f 1) :
    avg 0 1 (fun t => I.test t * f t) = avg I.l I.r f := by
  have h0 : I.r ≤ I.l+1 := by unfold len at h;linarith
  refine (turn_period (I.per.mul hf) I.l).trans ?_
  change avg I.l (I.l+1) (fun x => I.test x * f x) = _
  refine Eq.trans (avg_congr (g:=fun x => I.bar x * f x) fun _ hx =>
    congrArg (· * _) (I.test_unit h hx)) ?_
  have he : Set.Ioo I.l (I.l+1) ∩ I.line = Set.Ioo I.l I.r := by
    ext t
    simp only [Set.mem_inter_iff,line,Set.mem_Ioo,Set.mem_Ico]
    constructor
    · exact fun w => ⟨w.1.1,w.2.2⟩
    exact fun w => ⟨⟨w.1,w.2.trans_le h0⟩,w.1.le,w.2⟩
  rw [bar,chi_prod,avg,setIntegral_indicator (show MeasurableSet I.line from measurableSet_Ico),he]
  rfl

lemma test_mean (h : I.len ≤ 1) (u : ℝ) :
    avg 0 1 (fun t => I.test (t-u)) = I.len := by
  rw [turn_subtract I.per]
  have h0 : Function.Periodic (fun _ : ℝ => (1:ℝ)) 1 := fun _ => rfl
  simpa only [mul_one,avg_const I.ord,len] using I.localize h h0

end Tile
end Runner
