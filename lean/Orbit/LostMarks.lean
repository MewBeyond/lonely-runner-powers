import Orbit.ConflictTail

noncomputable section
open Finset
namespace Runner
namespace Trio.World
variable {A : World} {i j l : ℕ}

def miss (A : World) (s : ℝ) (i : ℕ) (a : Hue) : Signal :=
  fun x => A.marked s i a x - A.kept s i a x

def D (A : World) (s : ℝ) : Pair :=
  fun a b => A.farSum fun i l => correlate (A.miss s i a) (A.marked s l b)

lemma miss_nn (A : World) (s : ℝ) (i : ℕ) (a : Hue) (x : ℝ) :
    0 ≤ A.miss s i a x := sub_nonneg.mpr (kept_le ..)

lemma miss_ok (hi : i ∈ A.S) (s : ℝ) (a : Hue) :
    Tame (A.miss s i a) := (marked_ok hi s a).sub (kept_ok hi s a)

lemma miss_le (A : World) (s : ℝ) (i : ℕ) (x : ℝ) :
    ∑ a ∈ palette, A.miss s i a x ≤ A.conflictsAt s i x := by
  by_cases h : A.elect s i x
  · by_cases g : A.keep s i x
    · simpa only [miss,marked,kept,g,h,true_and,sub_self,sum_const_zero]
        using A.conflicts_nn s i x
    have u : ∑ a ∈ palette, A.miss s i a x ≤ ∑ a ∈ palette, A.marked s i a x :=
      sum_le_sum fun _ _ => sub_le_self _ (bit_nn _)
    exact u.trans ((A.marked_total s i x).trans ((bit_le _).trans (dropped h g)))
  have u : ∑ a ∈ palette, A.miss s i a x ≤ 0 := sum_nonpos fun a _ =>
    sub_nonpos.mpr ((bit_off fun z => h z.1).trans_le (bit_nn _))
  exact u.trans (A.conflicts_nn ..)

lemma miss_pair (hi : i ∈ A.S) (hl : l ∈ A.S) (s : ℝ) :
    (∑ a ∈ palette, ∑ b ∈ palette, correlate (A.miss s i a) (A.marked s l b)) ≤
    ∑ j ∈ A.between i, correlate (A.conflict s i j) (A.lit s l) := by
  have h := Reads.sum (I:=palette)
    (F:=fun a t => ∑ b ∈ palette, A.miss s i a t*A.marked s l b t)
    fun a _ => Reads.sum (I:=palette) (F:=fun b t => A.miss s i a t*A.marked s l b t)
      fun b _ => read_pair (miss_ok hi s a) (marked_ok hl s b)
  have g := Reads.sum (I:=A.between i)
    (F:=fun j t => A.conflict s i j t * A.lit s l t)
    (a:=fun j => correlate (A.conflict s i j) (A.lit s l))
    fun j hj => read_pair (conflict_clocked hi hj s).ok (lit_ok hl s)
  refine h.le g fun t => ?_
  simp_rw [← mul_sum,← sum_mul]
  exact mul_le_mul (A.miss_le s i t) (A.marked_total s l t)
    (sum_nonneg fun _ _ => bit_nn _) (A.conflicts_nn ..)

lemma lost_total (A : World) (s : ℝ) :
    ∑ a ∈ palette, ∑ b ∈ palette, A.D s a b ≤ 2*level*collision+dust := by
  refine le_trans ?_ (A.total_loss s)
  unfold D totalLoss farSum
  simp_rw [sum_comm (s:=palette) (t:=A.S)]
  refine sum_le_sum fun i hi => ?_
  simp_rw [sum_comm (s:=palette) (t:=A.distant i)]
  exact sum_le_sum fun _ hl => miss_pair hi (distant_iff.mp hl).1 s

lemma D_nn (A : World) (s : ℝ) (a b : Hue) : 0 ≤ A.D s a b :=
  sum_nonneg fun _ hi => sum_nonneg fun _ hl =>
    (read_pair (miss_ok hi s a) (marked_ok (distant_iff.mp hl).1 s b)).nn
      fun _ => mul_nonneg (miss_nn ..) (bit_nn _)

end Trio.World
end Runner
