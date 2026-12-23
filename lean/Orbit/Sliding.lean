import Orbit.FixedShift

noncomputable section
open Finset
namespace Runner
open MeasureTheory

def shiftTest (a b x r y : ℝ) := chi (Set.Ioc a b) (r-x+y)
variable {a b l r : ℝ} {I J : Tile} {v w : ℕ}

lemma shift_tame (a b r : ℝ) : Tame (Function.uncurry (fun x y => shiftTest a b x r y)) :=
  (Tame.of_chi measurableSet_Ioc).comp (u:=fun p : ℝ×ℝ => r-p.1+p.2) (by fun_prop)

lemma change_slide (h : a ≤ b) (J : Tile) (x r : ℝ) :
    avg a b (fun s => J.bar (x+s-r)) = avg J.l J.r (shiftTest a b x r) := by
  have he : shiftTest a b x r = chi (Set.Ioc (x-r+a) (x-r+b)) := by
    ext y
    have e : r-x+y ∈ Set.Ioc a b ↔ y ∈ Set.Ioc (x-r+a) (x-r+b) := by
      rw [Set.mem_Ioc,Set.mem_Ioc]; constructor <;> intro k <;> constructor <;> linarith
    by_cases hy : r-x+y ∈ Set.Ioc a b
    · exact (chi_pos hy).trans (chi_pos (e.mp hy)).symm
    exact (chi_out hy).trans (chi_out (mt e.mpr hy)).symm
  simp_rw [show ∀ s, x+s-r = x-r+s by intro;ring]
  rw [avg_translate h,he,Tile.bar,Tile.line,avg,avg,
    setIntegral_congr_set Ioo_ae_eq_Ioc,setIntegral_congr_set
      (Ioo_ae_eq_Ico (a:=J.l) (b:=J.r))]
  unfold chi
  rw [setIntegral_indicator measurableSet_Ico,setIntegral_indicator measurableSet_Ioc,
    Set.inter_comm]

lemma slide_intersection (h : a ≤ b) (I J : Tile) (r : ℝ) :
    avg a b (intersectionLen I J r) =
    avg I.l I.r (fun x => avg J.l J.r (shiftTest a b x r)) := by
  have hf : Tame (Function.uncurry (fun s x => J.bar (x+s-r))) :=
    J.bar_tame.comp (u:=fun p : ℝ×ℝ => p.2+p.1-r) (by fun_prop)
  exact (avg_swap hf ..).trans (avg_congr fun x _ => change_slide h J x r)

def sweepRate (v w : ℕ) (f g : ℕ → ℝ) (a b x y : ℝ) :=
  ∑ z ∈ labelSet (pitch v w), pairRate v w f g z * shiftTest a b x (offset v w z) y

lemma sweepRate_tame (v w : ℕ) (f g : ℕ → ℝ) (a b : ℝ) :
    Tame (Function.uncurry (sweepRate v w f g a b)) :=
  Tame.sum (s:=labelSet (pitch v w)) (F:=fun z (p : ℝ × ℝ) =>
    pairRate v w f g z * shiftTest a b p.1 (offset v w z) p.2)
    fun _ _ => (shift_tame ..).scale _

lemma slide_spread (h : a ≤ b) (v w : ℕ) (f g : ℕ → ℝ) (I J : Tile) :
    avg a b (spread v w f g I J) =
      avg I.l I.r (fun x => avg J.l J.r (sweepRate v w f g a b x)) := by
  let F := fun z s => pairRate v w f g z * intersectionLen I J (offset v w z) s
  have hF (z : ℤ) (_ : z ∈ labelSet (pitch v w)) : Band a b (F z) :=
    ((intersection_tame ..).scale _).band ..
  let H := fun z x y => pairRate v w f g z * shiftTest a b x (offset v w z) y
  have hH (z : ℤ) : Tame (Function.uncurry (H z)) := (shift_tame ..).scale _
  have h1 (x : ℝ) (z : ℤ) (_ : z ∈ labelSet (pitch v w)) : Band J.l J.r (H z x) :=
    ((hH z).left x).band ..
  have h2 (z : ℤ) (_ : z ∈ labelSet (pitch v w)) :
      Band I.l I.r (fun x => avg J.l J.r (H z x)) := ((hH z).integrate ..).band ..
  refine (avg_sum hF).trans ?_
  refine Eq.trans ?_ (avg_congr (fun x _ => (avg_sum (h1 x)).symm))
  rw [avg_sum h2]
  refine sum_congr rfl fun z _ => ?_
  unfold F H
  rw [avg_scale,slide_intersection h]
  simp only [avg_scale]

end Runner
