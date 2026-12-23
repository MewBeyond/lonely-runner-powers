import Orbit.BudgetMean

noncomputable section
open Finset
namespace Runner
def farCost (k : ℝ) (p : ℕ × ℕ) := (k/high p.1 p.2)^alpha * pairDelay p
def farPairs (k Z : ℝ) (S : Finset ℕ) :=
  (S ×ˢ S).filter fun p => k*Z < high p.1 p.2
def stride : ℝ := 2^32
def tailBudget := 8*meanBudget

lemma stride_pos : 0 < stride := by norm_num [stride]
lemma stride_large : 1 < stride := by norm_num [stride]
lemma stride_grow : stride^(1/16:ℝ) = 4 := by
  rw [stride,← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)]
  norm_num [show (32:ℝ)*(1/16) = ↑(2:ℕ) by norm_num]
lemma stride_drop : stride^(-(1/32):ℝ) = 1/2 := by
  rw [stride,← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)]
  norm_num [Real.rpow_neg_one]

variable {k Z : ℝ} {S : Finset ℕ}

lemma far_step (hs : PosSet S) (hk : 0 < k) (hn : (S.card:ℝ) ≤ k)
    (hz : 0 < Z) :
    ∑ p ∈ farPairs k Z S, farCost k p ≤
       4*meanBudget*k^2*Z^(-(1/32):ℝ) + ∑ p ∈ farPairs k (stride*Z) S, farCost k p := by
  let F := farPairs k Z S
  let I := fun p : ℕ × ℕ => (high p.1 p.2:ℝ) ≤ k*(stride*Z)
  have h1 : F.filter I ⊆ lowPairs k (stride*Z) S :=
    fun _ h => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩
  have h2 : F.filter (fun p => ¬ I p) ⊆ farPairs k (stride*Z) S :=
    fun _ h => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp h).1).1,lt_of_not_ge (mem_filter.mp h).2⟩
  rw [← sum_filter_add_sum_filter_not F I]
  apply add_le_add
  · refine le_trans (b:=∑ p ∈ lowPairs k (stride*Z) S, Z^(-alpha) * pairDelay p) ?_ ?_
    · apply le_trans _ (sum_le_sum_of_subset_of_nonneg h1 fun p _ _ =>
        mul_nonneg (by positivity) (pairDelay_nn p))
      refine sum_le_sum fun p h => mul_le_mul_of_nonneg_right ?_ (pairDelay_nn p)
      have he : k * Z < (high p.1 p.2:ℝ) := (mem_filter.mp (mem_filter.mp h).1).2
      have h0 := lt_trans (mul_pos hk hz) he
      have ht : k / (high p.1 p.2:ℝ) ≤ 1/Z := by
        rw [div_le_div_iff₀ h0 hz,one_mul];exact he.le
      rw [Real.rpow_neg hz.le,← one_div,← Real.one_rpow alpha,← Real.div_rpow
        (by norm_num) hz.le]
      exact Real.rpow_le_rpow (by positivity) ht (by norm_num [alpha])
    rw [← mul_sum]
    apply le_trans (mul_le_mul_of_nonneg_left
      (delay_mean hs hk hn (mul_pos stride_pos hz)) (by positivity))
    rw [Real.mul_rpow stride_pos.le hz.le,stride_grow]
    have he : Z^(-alpha)*Z^(1/16:ℝ) = Z^(-(1/32):ℝ) := by
      rw [← Real.rpow_add hz];norm_num [alpha]
    rw [← he]
    exact le_of_eq (by ring)
  exact sum_le_sum_of_subset_of_nonneg h2 fun p _ _ =>
    mul_nonneg (by positivity) (pairDelay_nn p)

lemma far_induction (hs : PosSet S) (hk : 0 < k) (hn : (S.card:ℝ) ≤ k)
    (hz : 0 < Z) (m : ℕ)
    (hb : ∀ p ∈ S ×ˢ S, (high p.1 p.2:ℝ) ≤ k*Z*stride^m) :
    ∑ p ∈ farPairs k Z S, farCost k p ≤ tailBudget*k^2*Z^(-(1/32):ℝ) := by
  induction m generalizing Z with
  | zero =>
    have he : farPairs k Z S = ∅ := by
      refine eq_empty_of_forall_notMem ?_
      intro p h
      obtain ⟨hp,h'⟩ := mem_filter.mp h
      exact h'.not_ge (by simpa using hb p hp)
    rw [he,sum_empty]
    have := meanBudget_pos
    unfold tailBudget
    positivity
  | succ m ih =>
    have he : ∀ p ∈ S ×ˢ S, (high p.1 p.2:ℝ) ≤ k*(stride*Z)*stride^m := by
      intro p h
      apply (hb p h).trans
      rw [pow_succ];exact le_of_eq (by ring)
    have H := ih (mul_pos stride_pos hz) he
    rw [Real.mul_rpow stride_pos.le hz.le,stride_drop] at H
    unfold tailBudget at H ⊢
    exact (far_step hs hk hn hz).trans (by linarith only [H])

theorem far_estimate (hs : PosSet S) (hk : 0 < k) (hn : (S.card:ℝ) ≤ k)
    (hz : 0 < Z) :
    ∑ p ∈ farPairs k Z S, farCost k p ≤ tailBudget*k^2*Z^(-(1/32):ℝ) := by
  let R := ∑ p ∈ S ×ˢ S, (high p.1 p.2:ℝ)
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (R/(k*Z)) stride_large
  refine far_induction hs hk hn hz m fun p h => ?_
  apply le_trans (single_le_sum (f:=fun p => (high p.1 p.2:ℝ))
    (fun _ _ => Nat.cast_nonneg _) h)
  exact ((div_lt_iff₀' (mul_pos hk hz)).mp hm).le

end Runner
