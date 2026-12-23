import Orbit.Envelopes

noncomputable section
open Finset
namespace Runner
open MeasureTheory

def patchAt (I : Schedule) (i : Mark) (s : ℝ) : Schedule :=
  fun v => (I v).patch s i
def envelope (I : Schedule) (i : Mark) (η T : ℝ) : Schedule :=
  fun v => (I v).expand ((I v).patch T i) (η*(I v).len)
def kernelTile (I : Schedule) (i : Mark) (η T : ℝ) : Schedule :=
  fun v => ((I v).patch T i).contractBy (η*(I v).len)
def moving (f : Panel) (I : Schedule) (i : Mark) : Row :=
  fun z p => flash f (patchAt I i p.1) (markTime i) z p

lemma Tile.patch_cont (I : Tile) (i : Mark) :
    Continuous (fun s => (I.patch s i).l) ∧ Continuous (fun s => (I.patch s i).r) := by
  cases i <;> constructor <;> simp only [patch,front,back,partLen] <;> fun_prop

lemma varying_tame (K : ℝ → Tile) (a u : ℝ)
    (hl : Continuous (fun s => (K s).l)) (hr : Continuous (fun s => (K s).r)) :
    Tame (fun p : Sample => (K p.1).test (p.2+a*p.1-u)) := by
  let E := fun j : ℤ => {p : Sample | (K p.1).l ≤ p.2+a*p.1-u-j ∧ p.2+a*p.1-u-j < (K p.1).r}
  have h (j : ℤ) : MeasurableSet (E j) :=
    (measurableSet_le (hl.comp continuous_fst).measurable
      (by fun_prop : Measurable fun p : Sample => p.2+a*p.1-u-j)).inter
        (measurableSet_lt (by fun_prop : Measurable fun p : Sample => p.2+a*p.1-u-j)
          (hr.comp continuous_fst).measurable)
  have he (p : Sample) : (K p.1).test (p.2+a*p.1-u) =
      (⋃ j, E j).indicator (fun _ => (1:ℝ)) p := by
    have e : p.2+a*p.1-u ∈ (K p.1).periodized ↔ p ∈ ⋃ j, E j := by
      simp only [Tile.periodized,Set.mem_setOf_eq,Tile.line,Set.mem_Ico,Set.mem_iUnion,E]
    by_cases hp : p ∈ ⋃ j, E j
    · exact (chi_pos (e.mpr hp)).trans (Set.indicator_of_mem hp (fun _ => (1:ℝ))).symm
    exact (chi_out (mt e.mp hp)).trans (Set.indicator_of_notMem hp (fun _ => (1:ℝ))).symm
  refine ⟨?_,1,fun p => ?_⟩
  · simp_rw [he]
    exact measurable_const.indicator (MeasurableSet.iUnion h)
  rw [abs_of_nonneg ((K p.1).test_nn _)]
  exact (K p.1).test_le _

lemma moving_readable (S : Finset ℕ) (f : Panel) (I : Schedule) (i : Mark) :
    Readable S (moving f I i) := by
  intro z _
  obtain ⟨hl,hr⟩ := (I z.1).patch_cont i
  exact (varying_tame (fun s => (I z.1).patch s i) (markTime i) (center z) hl hr).scale _

variable {S : Finset ℕ} {f : Panel} {I : Schedule} {k M η T : ℝ}

lemma FitsAll.patches (L : FitsAll S k M I) (i : Mark) (T : ℝ) :
    FitsAll S k M (patchAt I i T) :=
  fun v h => ((I v).patch_inside T i).fits (L v h)
lemma FitsAll.outer (L : FitsAll S k M I) (h : 0 ≤ η) (i : Mark) (T : ℝ) :
    FitsAll S k M (envelope I i η T) :=
  fun v g => (Tile.expand_inside ((I v).patch_inside T i)
    (mul_nonneg h (I v).len_nn)).fits (L v g)
lemma FitsAll.inner (L : FitsAll S k M I) (h : 0 ≤ η) (i : Mark) (T : ℝ) :
    FitsAll S k M (kernelTile I i η T) :=
  fun v g => (Tile.contract_inside _ (mul_nonneg h (I v).len_nn)).fits
    (L.patches i T v g)

end Runner
