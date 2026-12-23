import Orbit.RelationTriples
import Orbit.SmoothSystem

noncomputable section
open Finset
namespace Runner
namespace Trio

def separated (R : ℝ) (i j l : ℕ) :=
  R < high i j ∧ R < high i l ∧ R < high j l
instance (R : ℝ) (i j l : ℕ) : Decidable (separated R i j l) := by
  unfold separated;infer_instance

def cost₃ (R : ℝ) (K i j l : ℕ) : ℝ :=
  if separated R i j l then (rows K i j l).card else 0

def relations (S : Finset ℕ) (R : ℝ) (K : ℕ) :=
  ∑ i ∈ S, ∑ j ∈ S, ∑ l ∈ S, cost₃ R K i j l

lemma cost₃_nn (R : ℝ) (K i j l : ℕ) : 0 ≤ cost₃ R K i j l := by
  unfold cost₃;split <;> positivity

namespace World
variable {A : World} {i j l : ℕ} {s : ℝ} {U : A.System}

def fee (A : World) (i j : ℕ) : ℝ :=
  if A.R < high i j then 2*A.K*(1/(high i j:ℝ)) else 0
def tripleFee (A : World) (i j l : ℕ) :=
  cost₃ A.R A.K i j l + A.fee i j + A.fee i l + A.fee j l

lemma fee_nn (A : World) (i j : ℕ) : 0 ≤ A.fee i j := by unfold fee;split <;> positivity
lemma tripleFee_nn (A : World) (i j l : ℕ) : 0 ≤ A.tripleFee i j l :=
  add_nonneg (add_nonneg (add_nonneg (cost₃_nn ..) (fee_nn ..)) (fee_nn ..)) (fee_nn ..)

lemma Dominates.pair_le (h : A.Dominates s U) (hi : i ∈ A.S) (hj : j ∈ A.S)
    (a b : Hue) : correlate (A.kept s i a) (A.kept s j b) ≤
      correlate (U i a).x (U j b).x := by
  rw [← kept_clock₂ hi hj s a b]
  have h1 := ((read (kept_ok hi s a)).clock (A.kept_per i s a) A.Lpos).ok
  have h2 := ((read (kept_ok hj s b)).clock (A.kept_per j s b) A.Lpos).ok
  exact (read_pair h1 h2).le (read_pair (U i a).ok (U j b).ok) fun t =>
    mul_le_mul (h.kept hi a t) (h.kept hj b t) (bit_nn _) ((U i a).nn _)

lemma Dominates.triple_le (h : A.Dominates s U) (hi : i ∈ A.S) (hj : j ∈ A.S)
    (hl : l ∈ A.S) (a b c : Hue) :
    triple (A.kept s i a) (A.kept s j b) (A.kept s l c) ≤
      triple (U i a).x (U j b).x (U l c).x := by
  rw [← kept_clock₃ hi hj hl s a b c]
  have h1 := ((read (kept_ok hi s a)).clock (A.kept_per i s a) A.Lpos).ok
  have h2 := ((read (kept_ok hj s b)).clock (A.kept_per j s b) A.Lpos).ok
  have h3 := ((read (kept_ok hl s c)).clock (A.kept_per l s c) A.Lpos).ok
  refine (read_triple h1 h2 h3).le (read_triple (U i a).ok (U j b).ok (U l c).ok) fun t => ?_
  exact mul_le_mul (mul_le_mul (h.kept hi a t) (h.kept hj b t) (bit_nn _) ((U i a).nn _))
    (h.kept hl c t) (bit_nn _) (mul_nonneg ((U i a).nn _) ((U j b).nn _))

end World
end Trio
end Runner
