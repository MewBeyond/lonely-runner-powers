import Orbit.OrderAssembly

noncomputable section
open Finset
namespace Runner
namespace Trio
open Twelve Rational Slot

variable {u e t : Cell} {p g n : ℕ}

lemma overflow_le (hg : 0 < g) (hn : 0 < n) {M : ℕ}
    (h : ∀ p, ord p g + defect (ord p M) ≤ ord p n) (I : Finset ℕ) :
    Real.log g + overflow M I ≤ Real.log n := by
  have hg' := on_support hg (I:=I ∪ g.primeFactors) subset_union_right
  have ho : overflow M I ≤ overflow M (I ∪ g.primeFactors) :=
    sum_le_sum_of_subset_of_nonneg subset_union_left fun q _ _ =>
      mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
  rw [← hg']
  apply le_trans (add_le_add_left ho _)
  unfold overflow
  rw [← sum_add_distrib]
  refine le_trans (sum_le_sum ?_) (prime_log_le hn _)
  intro p _
  rw [powers,powers,← add_mul,← Nat.cast_add]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (h p)) (Real.log_natCast_nonneg _)

lemma speed_height (hO : O) (hu : Positive u) (he : Positive e) (ht : Positive t)
    (hg : 0 < g) (hs : scale₃ g t = coeffTimes u e) (hr : gcd₃ t=1)
    (hu' : gcd₃ u=1) (hw : Wide u) (ha : Adds t) :
    (7187/300000)*(Real.log (top₃ t)-90*Real.log 2) <
      3/8*(Real.log (volume₃ e)-Real.log g) := by
  obtain ⟨B,C,hb,hc⟩ := ha.orient ht hr
  have h := fibre_estimate hO hb
  have h₁ := overflow_le hg (volume₃_pos he)
    (defect_all hu he ht hg hs hr hu' hw ha) (Inputs (top₃ t) B C)
  rw [hc] at h₁
  linarith only [h,h₁]

lemma omit_one (e : Cell) (i : Slot) {U : ℕ} (hu : top₃ e ≤ U) :
    volume₃ e ≤ at₃ e i * U^2 := by
  have h (a) : at₃ e a ≤ U := (coord_top e a).trans hu
  have h' (a b) : at₃ e a * at₃ e b ≤ U^2 := by rw [sq];exact Nat.mul_le_mul (h a) (h b)
  cases i with
  | x => exact Nat.mul_le_mul_left _ (h' y z)
  | y => exact le_trans (by simp [volume₃,at₃];ring_nf;exact le_rfl :
    volume₃ e ≤ at₃ e y*(at₃ e x*at₃ e z)) (Nat.mul_le_mul_left _ (h' x z))
  | z => exact le_trans (by simp [volume₃,at₃];ring_nf;exact le_rfl :
    volume₃ e ≤ at₃ e z*(at₃ e x*at₃ e y)) (Nat.mul_le_mul_left _ (h' x y))

end Trio
end Runner
