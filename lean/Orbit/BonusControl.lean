import Orbit.LostMarks

noncomputable section
open Finset
namespace Runner
namespace Trio.World
variable {A : World} {i l : ℕ}

lemma pay_endpoints (hi : i ∈ A.S) (hl : l ∈ A.S) (s : ℝ) (a b : Hue) :
    correlate (A.marked s i a) (A.marked s l b) ≤
      correlate (A.kept s i a) (A.kept s l b) +
      correlate (A.miss s i a) (A.marked s l b) +
      correlate (A.miss s l b) (A.marked s i a) := by
  refine (read_pair (marked_ok hi s a) (marked_ok hl s b)).le
    (((read_pair (kept_ok hi s a) (kept_ok hl s b)).add
      (read_pair (miss_ok hi s a) (marked_ok hl s b))).add
        (read_pair (miss_ok hl s b) (marked_ok hi s a))) fun x => ?_
  have h := mul_nonneg (A.miss_nn s i a x) (A.miss_nn s l b x)
  unfold miss at *
  linarith only [h]

lemma Y_le (A : World) (s : ℝ) (a b : Hue) :
    A.Y s a b ≤ A.y s a b + A.D s a b + A.D s b a := by
  have g (i l : ℕ) (hi : i ∈ A.S) (hl : l ∈ A.distant i) :=
    pay_endpoints hi (distant_iff.mp hl).1 s a b
  unfold Y D
  rw [← far_flip A (fun i l => correlate (A.miss s i b) (A.marked s l a))]
  unfold y farSum
  rw [← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  refine (sum_le_sum (s:=A.distant i) fun l hl => g i l hi hl).trans ?_
  rw [sum_add_distrib,sum_add_distrib]
  apply add_le_add_right
  apply add_le_add_right
  refine sum_le_sum_of_subset_of_nonneg ?_ ?_
  · exact fun _ hl => mem_erase.mpr ⟨(separate (distant_apart hl) hi).symm,(distant_iff.mp hl).1⟩
  exact fun _ hl _ => (read_pair (kept_ok hi s a) (kept_ok (mem_of_mem_erase hl) s b)).nn
    fun _ => mul_nonneg (bit_nn _) (bit_nn _)

theorem bonus_control (A : World) (s : ℝ) :
    bonus (A.Y s) ≤ bonus (A.y s) + 7/12*(2*level*collision+dust) := by
  have h (a b : Hue) :
      prize a b * A.Y s a b ≤ prize a b * A.y s a b + 7/24 * A.D s a b + 7/24 * A.D s b a := by
    have e := mul_le_mul_of_nonneg_left (A.Y_le s a b) (prize_bounds a b).1
    rw [mul_add,mul_add] at e
    have g (u v) := mul_le_mul_of_nonneg_right (prize_bounds a b).2 (A.D_nn s u v)
    exact e.trans (add_le_add (add_le_add_left (g a b) _) (g b a))
  refine (sum_le_sum (s:=palette) fun a _ => sum_le_sum (s:=palette) fun b _ => h a b).trans ?_
  simp_rw [sum_add_distrib,← mul_sum]
  conv_lhs =>
    rhs
    rhs
    rw [sum_comm]
  rw [add_assoc,← add_mul,show (7:ℝ)/24+7/24=7/12 by norm_num]
  exact add_le_add_left (mul_le_mul_of_nonneg_left (A.lost_total s) (by norm_num)) _

end Trio.World
end Runner
