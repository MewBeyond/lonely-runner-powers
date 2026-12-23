import Orbit.Core
import Orbit.Outside

noncomputable section
open Finset
namespace Runner

def sweep (k : ℝ) (S : Finset ℕ) (c : ℕ → ℝ) (v : ℕ) (n : ℤ) (e y : ℝ) :=
  {x | peg k c v n e y ∈ own k S c v ∧
    x ∈ arc (node c v n + min (e*reach k v y) 0) (node c v n + max (e*reach k v y) 0)}

def strips (k : ℝ) (S : Finset ℕ) (c : ℕ → ℝ) (v : ℕ) (y : ℝ) :=
  ⋃ j ∈ range v, sweep k S c v j (-1) y ∪ sweep k S c v j 1 y

def fees (k : ℝ) (S : Finset ℕ) (c : ℕ → ℝ) (y : ℝ) :=
  ∑ v ∈ S, speedFee k S c v y

variable {k h a b x y l u e : ℝ} {v : ℕ} {n : ℤ} {S : Finset ℕ} {c : ℕ → ℝ}

lemma sweep_upper (hk : 0 < k) (hv : 0 < v) (hy : 0 < y) (he : |e| = 1)
    (n : ℤ) (S : Finset ℕ) (c : ℕ → ℝ) :
    y * area (sweep k S c v n e y) ≤ fee k S c v n e y := by
  by_cases h : peg k c v n e y ∈ own k S c v
  · rw [fee,chi_pos h,mul_one]
    simp only [sweep,h,true_and,Set.setOf_mem_eq]
    refine le_trans (mul_le_mul_of_nonneg_left (arc_upper ..) hy.le) ?_
    rw [add_sub_add_left_eq_sub,max_sub_min_eq_abs,zero_sub,abs_neg,abs_mul,he,
      abs_of_pos (reach_pos hk hv hy),one_mul,max_eq_left (reach_pos hk hv hy).le,
      reach,mul_div_cancel₀ _ hy.ne']
  simp only [sweep,h,false_and,Set.setOf_false,area_empty,fee,chi_out h,mul_zero,le_refl]

lemma strip_bound (hk : 0 < k) (hv : 0 < v) (hy : 0 < y) (S : Finset ℕ) (c : ℕ → ℝ) :
    y*area (strips k S c v y) ≤ speedFee k S c v y := by
  refine le_trans (mul_le_mul_of_nonneg_left (area_biUnion (range v) _) hy.le) ?_
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro j _
  refine le_trans (mul_le_mul_of_nonneg_left (area_union ..) hy.le) ?_
  rw [mul_add]
  exact add_le_add (sweep_upper hk hv hy (by norm_num) j S c) (sweep_upper hk hv hy
    (by norm_num) j S c)

lemma into_strip (hv : 0 < v) (hr : 0 < reach k v y)
    (h : peg k c v n e y ∈ own k S c v)
    (hx : |x-node c v n| ≤ reach k v y)
    (he : (e = -1 ∧ x ≤ node c v n) ∨ (e = 1 ∧ node c v n ≤ x)) :
    x ∈ strips k S c v y := by
  obtain ⟨j,hj,m,rfl⟩ := normalize_node hv n
  unfold peg at h
  rw [node_shift hv,add_right_comm,own_per] at h
  rw [node_shift hv,abs_le] at hx
  rw [node_shift hv] at he
  refine Set.mem_iUnion₂.mpr ⟨j,hj,?_⟩
  rcases he with ⟨rfl,z⟩|⟨rfl,z⟩
  · refine .inl ⟨h,m,?_,?_⟩
    · rw [min_eq_left (by linarith)]; linarith
    rw [max_eq_right (by linarith)];linarith
  refine .inr ⟨h,m,?_,?_⟩
  · rw [min_eq_right (by linarith)];linarith
  rw [max_eq_left (by linarith)]; linarith

lemma fees_band (k a b : ℝ) (S : Finset ℕ) (c : ℕ → ℝ) :
    Band a b (fees k S c) := Band.sum (F:=speedFee k S c) (fun _ _ => fee_band_speed ..)

lemma fee_total (hk : 0 < k) (hS : PosSet S) (ha : 1/k ≤ a) (hab : a ≤ b) (c : ℕ → ℝ) :
    avg a b (fun y => y*survival k S c (1/y)) + avg a b (fees k S c) ≤
      b^2 * survival k S c (1/b) := by
  have h0 : 0 < a := lt_of_lt_of_le (by positivity) ha
  refine le_trans (add_le_add le_rfl ?_) (outside_total h0 hab k S c)
  unfold fees
  rw [avg_sum (F:=speedFee k S c) (fun _ _ => fee_band_speed ..)]
  exact sum_le_sum fun v hv => fee_speed hk (hS v hv) ha hab S c

end Runner
