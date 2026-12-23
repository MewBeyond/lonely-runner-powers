import Orbit.LossRate

noncomputable section
open Finset
namespace Runner

lemma power_sum_from {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) {r : ℝ} (hr : r < -1) :
    ∑ i ∈ Ico a b, ((i+1:ℕ):ℝ)^r ≤ (a:ℝ)^(r+1)/(-r-1) := by
  have h : (0:ℝ) < a := by exact_mod_cast ha
  have ab : (a:ℝ) ≤ b := by exact_mod_cast hab
  have hd : AntitoneOn (fun x : ℝ => x^r) (Set.Icc (a:ℝ) b) :=
    fun _ hx _ _ he => Real.rpow_le_rpow_of_nonpos (h.trans_le hx.1) he (by linarith)
  refine (hd.sum_le_integral_Ico hab).trans ?_
  dsimp only
  rw [integral_rpow (.inr ⟨by linarith,by rw [Set.uIcc_of_le ab];exact fun e => h.not_ge e.1⟩)]
  rw [show -r-1 = -(r+1) by ring, div_neg, neg_div']
  rw [div_eq_mul_inv, div_eq_mul_inv]
  apply mul_le_mul_of_nonpos_right _ (inv_nonpos.mpr (by linarith))
  linarith only [Real.rpow_nonneg (h.le.trans ab) (r+1)]

lemma short_sum_ps : ∑ i ∈ range 64, ps (i+1) ≤ 285288439/100000000 := by
  calc
    _ ≤ ∑ i ∈ range 64, (sumUp (i+1):ℝ)/100000000 := by
      apply sum_le_sum
      intro i hi
      have a : 0 < i+1 := by omega
      have b : 0 < ((i+1:ℕ):ℝ) := by exact_mod_cast a
      have h := (Nat.cast_le (α:=ℝ)).mpr (psums i hi)
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h
      apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by positivity)
      apply le_of_mul_le_mul_left _ (pow_pos b 4)
      rw [ps3 a, div_pow, ← mul_div_assoc, le_div_iff₀ (by norm_num),one_mul]
      exact h
    _ = _ := by rw [← sum_div, ← Nat.cast_sum, ptot]; norm_num

lemma summable_ps : Summable ps := Real.summable_nat_rpow.mpr (by norm_num : -(4/3:ℝ) < -1)

lemma tsum_ps : ∑' n : ℕ, ps n ≤ 360288439/100000000 := by
  apply summable_ps.tsum_le_of_sum_le
  intro s
  let n := max 64 (s.sup id)
  have hn : 64 ≤ n := le_max_left _ _
  have hi : s ⊆ range (n+1) := by
    intro i h
    exact mem_range.mpr (Nat.lt_succ_of_le ((le_sup (f:=id) h).trans (le_max_right _ _)))
  refine (sum_le_sum_of_subset_of_nonneg hi (fun i _ _ => ps_nn i)).trans ?_
  rw [sum_range_succ',← sum_range_add_sum_Ico _ hn]
  have h := power_sum_from (by decide : 1 ≤ 64) hn (by norm_num : -(4/3:ℝ) < -1)
  have e : (64:ℝ)^(-(4/3:ℝ)+1) = 1/4 := by
    rw [show (64:ℝ) = 4^(3:ℕ) by norm_num,
      ← Real.rpow_natCast_mul (show (0:ℝ) ≤ 4 by norm_num)]
    norm_num
  rw [show ((64:ℕ):ℝ) = 64 by norm_num,e] at h
  have e0 : ps 0 = 0 := by unfold ps; rw [Nat.cast_zero,Real.zero_rpow (by norm_num)]
  change (∑ i ∈ Ico 64 n, ps (i+1)) ≤ _ at h
  linarith only [e0,h,short_sum_ps]

end Runner
