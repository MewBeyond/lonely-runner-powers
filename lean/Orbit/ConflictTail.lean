import Orbit.FarPairs

noncomputable section
open Finset
namespace Runner
namespace Trio.World
variable {A : World} {i j l : ℕ}

lemma conflict_mass (hi : i ∈ A.S) (hj : j ∈ A.between i) (s : ℝ) :
    0 ≤ mean (A.conflict s i j) ∧ mean (A.conflict s i j) ≤ A.rate := by
  have h := read (conflict_clocked hi hj s).ok
  refine ⟨h.nn fun _ => mul_nonneg (bit_nn _) (bit_nn _), ?_⟩
  refine (h.le (read (lit_ok hi s)) ?_).trans (lit_mass hi s)
  exact fun x => mul_le_of_le_one_right (bit_nn _) (bit_le _)

lemma inverse_gcd (hi : i ∈ A.S) (hj : j ∈ A.between i) (hl : l ∈ A.S) :
    1/(high (i.gcd j) l:ℝ) ≤ A.R*(1/(high i l:ℝ)) := by
  have g : (high i l:ℝ) ≤ A.R*high (i.gcd j) l := by
    have ht := high_through_gcd (A.speeds _ hi) (A.speeds _ hl) j
    exact (show (high i l:ℝ) ≤ (high i j:ℝ)*high (i.gcd j) l by exact_mod_cast ht).trans
      (mul_le_mul_of_nonneg_right (between_iff.mp hj).2.2.2 (by positivity))
  rw [← div_eq_mul_one_div]
  exact (div_le_div_iff₀ (Nat.cast_pos.mpr (high_pos (Nat.gcd_pos_of_pos_left j
    (A.speeds _ hi)) l)) (Nat.cast_pos.mpr (high_pos (A.speeds _ hi) l))).mpr
    (by rw [one_mul];exact g)

lemma blocked_pair (hi : i ∈ A.S) (hj : j ∈ A.between i) (hl : l ∈ A.S) (s : ℝ) :
    correlate (A.conflict s i j) (A.lit s l) ≤
      mean (A.conflict s i j)*A.rate + 24*(4*A.R^2)*A.rate*(1/(high i l:ℝ)) := by
  have hp := A.Rp
  have h := covariance (Nat.gcd_pos_of_pos_left j (A.speeds _ hi)) (A.speeds _ hl)
    (conflict_clocked hi hj s)
    ((lit_clocked hl s).looser (show 2 ≤ 4*A.R by linarith only [A.R1]))
    (by positivity) (conflict_mass hi hj s).2 (lit_mass hl s)
  refine (sub_le_iff_le_add'.mp (le_of_abs_le h)).trans (add_le_add
    (mul_le_mul_of_nonneg_left (lit_mass hl s) (conflict_mass hi hj s).1) ?_)
  have := A.rate_pos
  exact (mul_le_mul_of_nonneg_left (inverse_gcd hi hj hl)
    (show 0 ≤ 24*(4*A.R)*A.rate by positivity)).trans_eq (by ring)

lemma distant_size (A : World) (i : ℕ) : ((A.distant i).card:ℝ) ≤ A.k := by
  rw [← A.size]
  exact Nat.cast_le.mpr (card_le_card (filter_subset ..))

lemma blocked_row (hi : i ∈ A.S) (hj : j ∈ A.between i) (s : ℝ) :
    ∑ l ∈ A.distant i, correlate (A.conflict s i j) (A.lit s l) ≤
      2*level*mean (A.conflict s i j) + A.cost (4*A.R^2) := by
  refine (sum_le_sum (s:=A.distant i) fun l hl =>
    blocked_pair hi hj (distant_iff.mp hl).1 s).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]
  apply add_le_add
  · refine (mul_le_mul_of_nonneg_right (A.distant_size i)
      (mul_nonneg (conflict_mass hi hj s).1 A.rate_pos.le)).trans_eq ?_
    have := A.kpos
    rw [rate];field_simp
  have := A.rate_pos
  exact mul_le_mul_of_nonneg_left (A.beyond_size hi) (by positivity)

def totalLoss (A : World) (s : ℝ) :=
  A.farSum fun i l => ∑ j ∈ A.between i, correlate (A.conflict s i j) (A.lit s l)

lemma total_loss (A : World) (s : ℝ) :
    A.totalLoss s ≤ 2*level*collision+dust := by
  have h : A.totalLoss s ≤ ∑ i ∈ A.S, (2*level*(∑ j ∈ A.between i, mean (A.conflict s i j)) +
      bp (A.t/15)*A.cost (4*A.R^2)) := by
    refine sum_le_sum fun i hi => ?_
    rw [sum_comm]
    refine (sum_le_sum (s:=A.between i) fun j hj => blocked_row hi hj s).trans ?_
    rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
    have g : A.between i ⊆ room A.S i A.R := fun l hl =>
      mem_filter.mpr ⟨(between_iff.mp hl).1,(between_iff.mp hl).2.2.2⟩
    have := A.Rp
    exact add_le_add_left (mul_le_mul_of_nonneg_right
      ((Nat.cast_le.mpr (card_le_card g)).trans (A.to_radius hi))
      (A.cost_pos (by positivity)).le) _
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,A.size] at h
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_left (A.collision_bound s)
    (by norm_num [level])) A.loss_cost)

end Trio.World
end Runner
