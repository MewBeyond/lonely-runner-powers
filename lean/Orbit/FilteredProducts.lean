import Orbit.Acoustic
import Orbit.HarmonicProducts

noncomputable section
open Finset
namespace Runner
namespace Trio.World
variable {A : World} {i j l : ℕ} {s : ℝ} {U : A.System}

lemma not_together (hi : i ∈ A.S) (hj : j ∈ A.S) (ne : i ≠ j)
    (e : ¬ A.apart i j) (s : ℝ) (a b : Hue) (t : ℝ) :
    A.kept s i a t = 0 ∨ A.kept s j b t = 0 := by
  by_contra! h
  exact e (spaced hi hj (kept_spec h.1).1 (kept_spec h.2).1 ne)

lemma Dominates.fee₂ (h : A.Dominates s U) (hi : i ∈ A.S) (hj : j ∈ A.S)
    (ne : i ≠ j) (a b : Hue) : correlate (A.kept s i a) (A.kept s j b) ≤
      A.cap s i a * A.cap s j b + A.fee i j * (6/A.k:ℝ)^2 := by
  by_cases he : A.apart i j
  · refine (h.pair_le hi hj a b).trans ?_
    refine (Cover.double_bound (fun _ hn => h.coeff hi a hn) (fun _ hn => h.coeff hj b hn)).trans
      (add_le_add ?_ ?_)
    · exact mul_le_mul ((h _ hi a).2 0 (zero_mem_band _)) ((h _ hj b).2 0 (zero_mem_band _))
        (norm_nonneg _) (cap_nn hi s a)
    unfold apart at he
    rw [fee,if_pos he]
    exact mul_le_mul_of_nonneg_right (pair_count (A.speeds _ hi) (A.speeds _ hj) A.Nk)
      (sq_nonneg _)
  refine le_trans (b:=0) ?_ (add_nonneg (mul_nonneg (cap_nn hi s a) (cap_nn hj s b))
    (mul_nonneg (fee_nn ..) (sq_nonneg _)))
  exact (read_pair (kept_ok hi s a) (kept_ok hj s b)).le (Reads.const 0)
    fun t => (mul_eq_zero.mpr (not_together hi hj ne he s a b t)).le

lemma Dominates.fee₃ (h : A.Dominates s U) (hi : i ∈ A.S) (hj : j ∈ A.S) (hl : l ∈ A.S)
    (e₁ : i ≠ j) (e₂ : i ≠ l) (e₃ : j ≠ l) (a b c : Hue) :
    triple (A.kept s i a) (A.kept s j b) (A.kept s l c) ≤
      A.cap s i a * A.cap s j b * A.cap s l c + A.tripleFee i j l * (6/A.k:ℝ)^3 := by
  have hp := mul_nonneg (cap_nn hi s a) (cap_nn hj s b)
  by_cases he : separated A.R i j l
  · refine (h.triple_le hi hj hl a b c).trans ?_
    refine (Cover.triple_bound (fun _ hn => h.coeff hi a hn) (fun _ hn => h.coeff hj b hn)
      (fun _ hn => h.coeff hl c hn)).trans (add_le_add ?_ ?_)
    · exact mul_le_mul (mul_le_mul ((h _ hi a).2 0 (zero_mem_band _))
        ((h _ hj b).2 0 (zero_mem_band _)) (norm_nonneg _) (cap_nn hi s a))
        ((h _ hl c).2 0 (zero_mem_band _)) (norm_nonneg _) hp
    simp only [tripleFee,cost₃,fee,if_pos he,if_pos he.1,if_pos he.2.1,if_pos he.2.2]
    exact mul_le_mul_of_nonneg_right
      (all_count (A.speeds _ hi) (A.speeds _ hj) (A.speeds _ hl) A.Nk) (by positivity)
  refine le_trans (b:=0) ?_ (add_nonneg (mul_nonneg hp (cap_nn hl s c))
    (mul_nonneg (tripleFee_nn ..) (by positivity)))
  refine (read_triple (kept_ok hi s a) (kept_ok hj s b) (kept_ok hl s c)).le
    (Reads.const 0) fun t => ?_
  apply le_of_eq
  by_contra ht
  have h1 := (kept_spec (left_ne_zero_of_mul (left_ne_zero_of_mul ht))).1
  have h2 := (kept_spec (right_ne_zero_of_mul (left_ne_zero_of_mul ht))).1
  have h3 := (kept_spec (right_ne_zero_of_mul ht)).1
  exact he ⟨spaced hi hj h1 h2 e₁,spaced hi hl h1 h3 e₂,spaced hj hl h2 h3 e₃⟩

end Trio.World
end Runner
