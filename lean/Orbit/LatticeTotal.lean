import Orbit.PayLists

noncomputable section
open Finset
namespace Runner
namespace Trio

def SparseHeights (S : Finset ℕ) (t : ℝ) :=
  ∀ x : ℝ, t/10 ≤ x → ((shortSet S (bp x)).card:ℝ) ≤ bp ((1+1/256)*t+3*x/4)

variable {S : Finset ℕ} {t : ℝ} {κ : ℕ}

lemma heights₃ (hs : PosSet S) (H : ValGap 3 S)
    (ht : (S.card:ℝ)=bp t) (hx : 5242880≤t) : SparseHeights S t := by
  intro x h
  exact (count_three hs H ht (by linarith : 524288≤x)).trans (bp_mono (by linarith))

lemma heights₄ (hs : PosSet S) (H : ValGap 4 S)
    (ht : (S.card:ℝ)=bp t) (hx : 0≤t) : SparseHeights S t :=
  fun x _ => (count_four_bp hs H ht x).trans (bp_mono (by linarith))

lemma lattice_total (hs : SparseHeights S t) (ht : 500000≤t) (hk : 180*(κ:ℝ)≤t) :
    ∑ u ∈ project S, bill S t κ u ≤ bp (3*t-100) := by
  let m := fun i : ℕ => (1+1/256)*t+3*(t/10+i+1)/4
  let x := 6+2*(κ+t)+(1+1/256)*t-t/40
  have he (i : ℕ) (_ : i ∈ expanse S) : ((bigSet S t i).card:ℝ) ≤ bp (m i) :=
    hs _ (by have := Nat.cast_nonneg (α:=ℝ) i;linarith)
  refine (charge_total (project S) (largePrice t κ) he).trans ?_
  refine le_trans (b:=∑ i ∈ expanse S, bp (x-(1/4)*i)) ?_ ?_
  · exact sum_le_sum fun _ _ => bp_mono (by unfold largePrice m x;linarith)
  refine (declining (show (0:ℝ)<1/4 by norm_num) (by norm_num) x _).trans ?_
  rw [show (4:ℝ)/(1/4) = bp 4 by norm_num [bp],← bp_add,bp_le]
  unfold x;linarith

end Trio
end Runner
