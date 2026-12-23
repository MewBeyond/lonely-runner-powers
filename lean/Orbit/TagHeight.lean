import Orbit.DirectionContacts

noncomputable section
open Finset
namespace Runner
namespace Directions
open Rational

variable {C : Chart} {h W U D : ℕ} {x y : Leaf C h W U}

def prominent (l : Leaf C h W U) :=
  size C.Y ≤ 2*W*(pair l.row C.Y).natAbs

lemma height_control (b : Room h W U D) (l : Leaf C h W U) (hl : prominent l) :
    ambient C ≤ Real.log l.R + 5*cost U := by
  have h₀ : l.D ≤ U^2 := by
    have hq := l.data.small.trans (Nat.pow_le_pow_left b.rangeW 2)
    omega
  have hs : 2*size C.Y ≤ l.R*(2*U)^5 := by
    calc
      _ ≤ 2*(2*U*(U^2*l.R*U^2)) := by
        apply Nat.mul_le_mul_left
        apply le_trans hl
        exact Nat.mul_le_mul (Nat.mul_le_mul_left _ b.rangeW) (l.tag_size.trans
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h₀)))
      _ ≤ _ := by ring_nf;omega
  have hn : 0 < (size C.Y:ℝ) := by exact_mod_cast ambient_pos C
  have hu : 0 < (U:ℝ) := by exact_mod_cast b.up
  have hr : 0 < (l.R:ℝ) := by exact_mod_cast l.rpos
  have he : 2*(size C.Y:ℝ) ≤ l.R*(2*(U:ℝ))^5 := by exact_mod_cast hs
  refine (Real.log_le_log (by positivity) he).trans ?_
  rw [Real.log_mul hr.ne' (by positivity),Real.log_pow,cost]
  push_cast
  linarith

lemma entry_fee (b : Room h W U D) (l : Leaf C h W U) (hl : prominent l) :
    ambient C + 4*cost U ≤ 16*cost U*Real.log l.R := by
  have hr : 693/1000 ≤ Real.log l.R :=
    logTwoLo.le.trans (Real.log_le_log (by norm_num) (by exact_mod_cast
      (show 2 ≤ l.R from l.rp)))
  have hc := cost_ge b.up
  have h := height_control b l hl
  linarith only [h,mul_le_mul_of_nonneg_left hr (show 0 ≤ cost U by linarith),
    le_mul_of_one_le_left (show 0 ≤ Real.log l.R by linarith) hc,hc]

lemma regular_count (P₀ : Rational.P) (b : Room h W U D)
    {I : Finset (Leaf C h W U)} (hc : Cluster D I) (hv : ∀ l ∈ I, viable C b l)
    (hg : ∀ l ∈ I, prominent l) :
    (I.card:ℝ) ≤ 1536*scale h W D*cost U := by
  have hu : 0 < cost U := lt_of_lt_of_le one_pos (cost_ge b.up)
  have ha := ambient_nn C
  apply le_of_mul_le_mul_right _ (show 0 < ambient C + 4*cost U by positivity)
  have h := sum_le_sum (fun l hl => entry_fee b l (hg l hl))
  rw [sum_const,nsmul_eq_mul,← mul_sum] at h
  refine h.trans ((mul_le_mul_of_nonneg_left (cluster_budget P₀ b hc hv)
    (by positivity)).trans_eq ?_)
  ring

end Directions
end Runner
