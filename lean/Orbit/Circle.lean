import Orbit.Arc

noncomputable section
open Finset
namespace Runner
open MeasureTheory

def wrap (x : ℝ) := |x - (round x : ℝ)|
def distV (k : ℝ) (c : ℕ → ℝ) (v : ℕ) (x : ℝ) := 2*k*wrap (v*x-c v)
def good (k : ℝ) (S : Finset ℕ) (c : ℕ → ℝ) (l : ℝ) :=
  {x : ℝ | ∀ v ∈ S, l < distV k c v x}
def survival (k : ℝ) (S : Finset ℕ) (c : ℕ → ℝ) (l : ℝ) := area (good k S c l)

variable {k b x y l : ℝ} {S : Finset ℕ} {v u : ℕ} {n : ℤ} {c : ℕ → ℝ}
lemma wrap_nn (x : ℝ) : 0 ≤ wrap x := abs_nonneg _
lemma wrap_le (x : ℝ) (n : ℤ) : wrap x ≤ |x-n| := round_le ..
lemma wrap_shift (x : ℝ) (n : ℤ) : wrap (x+n) = wrap x := by
  simp only [wrap,round_add_intCast,Int.cast_add,add_sub_add_right_eq_sub]

lemma wrap_diff (x y : ℝ) : wrap x - wrap y ≤ |x-y| := by
  have h := abs_sub_abs_le_abs_sub (x-round y) (y-round y)
  rw [sub_sub_sub_cancel_right] at h
  exact (sub_le_sub (wrap_le x (round y)) le_rfl).trans h

lemma wrap_cont : Continuous wrap := by
  refine (LipschitzWith.of_dist_le_mul (K:=1) ?_).continuous
  intro x y
  simp only [Real.dist_eq,NNReal.coe_one,one_mul,abs_le]
  exact ⟨neg_le_sub_iff_le_add.mpr (by linarith [wrap_diff y x,abs_sub_comm x y]),wrap_diff x y⟩

lemma wrap_at (h : |x-n| < 1/2) : wrap x = |x-n| := by
  obtain ⟨a,b⟩ := abs_lt.mp h
  have e : round x = n := by
    rw [round_eq,Int.floor_eq_iff]
    constructor <;> linarith
  rw [wrap,e]

lemma distV_cont (k : ℝ) (c : ℕ → ℝ) (v : ℕ) : Continuous (distV k c v) :=
  continuous_const.mul (wrap_cont.comp (by fun_prop : Continuous fun x : ℝ => v*x-c v))

lemma distV_per (k : ℝ) (c : ℕ → ℝ) (v : ℕ) (x : ℝ) (n : ℤ) :
    distV k c v (x+n) = distV k c v x := by
  have h : (v:ℝ)*(x+n)-c v = v*x-c v+↑((v:ℤ)*n) := by push_cast;ring
  rw [distV,h,wrap_shift]; rfl

lemma good_meas (k : ℝ) (S : Finset ℕ) (c : ℕ → ℝ) (l : ℝ) : MeasurableSet (good k S c l) := by
  simp only [good,Set.setOf_forall]
  exact MeasurableSet.iInter (fun v => MeasurableSet.iInter (fun _ =>
    measurableSet_lt measurable_const (distV_cont _ _ v).measurable))

lemma surv_nn (k : ℝ) (S : Finset ℕ) (c : ℕ → ℝ) (l : ℝ) : 0 ≤ survival k S c l := area_nn _
lemma surv_le (k : ℝ) (S : Finset ℕ) (c : ℕ → ℝ) (l : ℝ) : survival k S c l ≤ 1 := area_le_one _
lemma surv_anti (k : ℝ) (S : Finset ℕ) (c : ℕ → ℝ) : Antitone (survival k S c) :=
  fun _ _ h => area_mono (fun _ hx v hv => h.trans_lt (hx v hv))

lemma surv_witness (h : 0 < survival k S c l) : ∃ x ∈ Set.Ioo (0:ℝ) 1, x ∈ good k S c l := by
  by_contra! hn
  have e : Set.Ioo 0 1 ∩ good k S c l = ∅ := Set.eq_empty_of_forall_notMem
    fun x h0 => hn x h0.1 h0.2
  simp [survival,area,e] at h

end Runner
