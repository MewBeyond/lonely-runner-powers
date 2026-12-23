import Orbit.CovarianceBudget

noncomputable section
open Finset
namespace Runner
namespace Trio.World
variable {A : World} {i l : ℕ}

def farSum (A : World) (u : ℕ → ℕ → ℝ) :=
  ∑ i ∈ A.S, ∑ l ∈ A.distant i, u i l

def Y (A : World) (s : ℝ) : Pair :=
  fun a b => A.farSum fun i l => correlate (A.marked s i a) (A.marked s l b)

lemma far_flip (A : World) (u : ℕ → ℕ → ℝ) :
    A.farSum (fun i l => u l i) = A.farSum u := by
  unfold farSum distant remote
  simp_rw [sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [high_swap]

lemma split_size (A : World) (i : ℕ) (f : ℕ → ℝ) :
    ∑ l ∈ A.S, f l =
      ∑ l ∈ A.distant i, f l + ∑ l ∈ room A.S i A.k, f l := by
  simpa only [distant,remote,room,not_lt] using
    (sum_filter_add_sum_filter_not A.S (fun l => (A.k:ℝ)<high i l) f).symm

lemma mark_scaled (hi : i ∈ A.S) (s : ℝ) (a : Hue) :
    mean (clock A.L (A.marked s i a)) = mean (A.marked s i a) :=
  mean_clock (marked_ok hi s a) (marked_per hi s a) A.Lpos

lemma mark_correlate (hi : i ∈ A.S) (hl : l ∈ A.S) (s : ℝ) (a b : Hue) :
    correlate (clock A.L (A.marked s i a)) (clock A.L (A.marked s l b)) =
    correlate (A.marked s i a) (A.marked s l b) :=
  mean_clock ((marked_ok hi s a).mul (marked_ok hl s b))
    ((marked_per hi s a).mul (marked_per hl s b)) A.Lpos

lemma far_estimate (hi : i ∈ A.S) (hl : l ∈ A.S) (s : ℝ) (a b : Hue) :
    mean (A.marked s i a)*mean (A.marked s l b) ≤
      correlate (A.marked s i a) (A.marked s l b) +
      24*A.spread*A.rate*(1/(high i l:ℝ)) := by
  have h := covariance (A.speeds _ hi) (A.speeds _ hl) (mark_clocked hi s a)
    (mark_clocked hl s b) A.spread_pos.le
    ((mark_scaled hi s a).trans_le (mark_mass hi s a))
    ((mark_scaled hl s b).trans_le (mark_mass hl s b))
  rw [mark_scaled hi s a,mark_scaled hl s b,mark_correlate hi hl s a b,abs_sub_comm] at h
  exact sub_le_iff_le_add'.mp (le_of_abs_le h)

lemma far_row (hi : i ∈ A.S) (s : ℝ) (a b : Hue) :
    ∑ l ∈ A.S, mean (A.marked s i a)*mean (A.marked s l b) ≤
    (∑ l ∈ A.distant i, correlate (A.marked s i a) (A.marked s l b)) +
      A.cost A.spread + A.fringe := by
  rw [split_size]
  apply add_le_add
  · refine (sum_le_sum (s:=A.distant i) fun l hl => far_estimate hi (distant_iff.mp hl).1 s a b).trans ?_
    rw [sum_add_distrib,← mul_sum]
    exact add_le_add_left (mul_le_mul_of_nonneg_left (A.beyond_size hi)
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤24) A.spread_pos.le) A.rate_pos.le)) _
  have h : ∑ l ∈ room A.S i A.k, mean (A.marked s i a)*mean (A.marked s l b) ≤
      ∑ _l ∈ room A.S i A.k, A.rate^2 := by
    refine sum_le_sum fun l hl => ?_
    have g := (mem_filter.mp hl).1
    rw [sq]
    exact mul_le_mul (mark_mass hi s a) (mark_mass g s b)
      ((read (marked_ok g s b)).nn fun _ => bit_nn _) A.rate_pos.le
  rw [sum_const,nsmul_eq_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_right (A.to_size hi) (sq_nonneg _))

lemma far_lower (A : World) (s : ℝ) (a b : Hue) : square (A.raw s) a b ≤ A.Y s a b + dust := by
  unfold square raw
  rw [sum_mul]
  simp_rw [mul_sum]
  refine (sum_le_sum fun _ hi => far_row hi s a b).trans ?_
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,A.size]
  rw [add_assoc]
  exact add_le_add_left ((add_le_add A.spread_cost A.fringe_cost).trans_eq (add_halves _)) _

end Trio.World
end Runner
