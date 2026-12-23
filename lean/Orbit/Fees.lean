import Orbit.FilteredProducts

noncomputable section
open Finset
namespace Runner
namespace Trio

def FewRows (S : Finset ℕ) (R : ℝ) (K k : ℕ) : Prop :=
  relations S R K ≤ (k:ℝ)^3/2^70

namespace World
variable (A : World)

def duet := ∑ i ∈ A.S, ∑ j ∈ A.S, A.fee i j
def chorus := ∑ i ∈ A.S, ∑ j ∈ A.S, ∑ l ∈ A.S, A.tripleFee i j l

lemma duet_unit : (2*A.K:ℝ)*(5/bp (A.t/30)) ≤ A.k/2^70 := by
  rw [A.Kbp,A.kbp]
  refine le_trans (b:=bp 4*bp (A.κ+A.t)/bp (A.t/30)) ?_ ?_
  · rw [show 2*bp (A.κ+A.t)*(5/bp (A.t/30)) =
        10*bp (A.κ+A.t)/bp (A.t/30) by ring]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (show 10 ≤ bp 4 by norm_num [bp]) (bp_nn _)) (bp_nn _)
  rw [show (2:ℝ)^70 = bp 70 by norm_num [bp],← bp_add,← bp_sub,← bp_sub,bp_le]
  linarith only [A.tb,A.tκ]

lemma duet_bound : A.duet ≤ (A.k:ℝ)^2 / 2^70 := by
  have h (i : ℕ) (hi : i ∈ A.S) : ∑ j ∈ A.S, A.fee i j ≤ A.k/2^70 := by
    simp only [fee,← sum_filter,← mul_sum]
    exact (mul_le_mul_of_nonneg_left (A.beyond_radius hi)
      (by positivity : (0:ℝ)≤2*A.K)).trans A.duet_unit
  exact (sum_le_sum h).trans_eq (by rw [sum_const,nsmul_eq_mul,A.size];ring)

lemma chorus_eq : A.chorus = relations A.S A.R A.K + 3*A.k*A.duet := by
  unfold chorus tripleFee relations
  have e : ∑ _i ∈ A.S, ∑ j ∈ A.S, ∑ l ∈ A.S, A.fee j l = (A.k:ℝ)*A.duet := by
    rw [sum_const,nsmul_eq_mul,A.size];rfl
  have f : ∑ i ∈ A.S, ∑ _j ∈ A.S, ∑ l ∈ A.S, A.fee i l = (A.k:ℝ)*A.duet := by
    rw [sum_comm];exact e
  have g : ∑ i ∈ A.S, ∑ j ∈ A.S, ∑ _l ∈ A.S, A.fee i j = (A.k:ℝ)*A.duet := by
    simp_rw [sum_const,nsmul_eq_mul,A.size,← mul_sum]
    rfl
  simp only [sum_add_distrib,e,f,g]
  ring

lemma chorus_bound (h : FewRows A.S A.R A.K A.k) :
    A.chorus ≤ 4*(A.k:ℝ)^3/2^70 := by
  rw [chorus_eq]
  exact (add_le_add h (mul_le_mul_of_nonneg_left A.duet_bound
    (by positivity : 0 ≤ (3:ℝ)*A.k))).trans_eq (by ring)

lemma paid₂ : A.duet*(6/A.k:ℝ)^2 ≤ dust/2 := by
  refine (mul_le_mul_of_nonneg_right A.duet_bound (sq_nonneg _)).trans ?_
  have := A.kpos
  rw [dust];field_simp;norm_num

lemma paid₃ (h : FewRows A.S A.R A.K A.k) : A.chorus*(6/A.k:ℝ)^3 ≤ dust/2 := by
  refine (mul_le_mul_of_nonneg_right (A.chorus_bound h) (by positivity :
    0 ≤ (6/A.k:ℝ)^3)).trans ?_
  have := A.kpos
  rw [dust];field_simp;norm_num

end World
end Trio
end Runner
