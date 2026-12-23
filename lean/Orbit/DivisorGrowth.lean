import Orbit.Sector

noncomputable section
open Finset
namespace Runner
lemma tau_subpoly (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 0 < n → tauDiv n ^ k ≤ C*n := by
  obtain ⟨B,hb⟩ := (tendsto_pow_const_div_const_pow_of_one_lt k
    (show (1:ℝ) < 2 by norm_num)).bddAbove_range
  let A := max 1 (2*B)
  have hA : 1 ≤ A := le_max_left ..
  have h0 : 0 < A := lt_of_lt_of_le zero_lt_one hA
  let g := fun p : ℕ => if p < 2^k then A else 1
  have he (p m : ℕ) (h : 2 ≤ p) : ((m:ℝ)+1)^k ≤ g p*(p:ℝ)^m := by
    have hp : (2:ℝ) ≤ p := by exact_mod_cast h
    by_cases h1 : p < 2^k
    · have hx := hb (Set.mem_range_self (f:=fun n : ℕ => (n:ℝ)^k/2^n) (m+1))
      rw [Nat.cast_add,Nat.cast_one,div_le_iff₀ (by positivity),pow_succ] at hx
      unfold g
      rw [if_pos h1]
      apply le_trans _ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hp m) h0.le)
      linarith only [hx,mul_le_mul_of_nonneg_right (le_max_right (1:ℝ) (2*B))
        (by positivity : (0:ℝ) ≤ 2^m)]
    unfold g
    rw [if_neg h1,one_mul]
    have hi : (m:ℝ)+1 ≤ 2^m := by exact_mod_cast (show m+1 ≤ 2^m from Nat.lt_two_pow_self)
    apply le_trans (pow_le_pow_left₀ (by positivity) hi k)
    rw [← pow_mul,mul_comm m,pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast le_of_not_gt h1) _
  refine ⟨A^(2^k:ℕ),one_le_pow₀ hA,fun n hn => ?_⟩
  have hg : ∏ p ∈ n.primeFactors, g p ≤ A^(2^k:ℕ) := by
    simp only [g,prod_ite,prod_const,one_pow,mul_one]
    apply pow_le_pow_right₀ hA
    simpa only [card_range] using card_le_card
      (show n.primeFactors.filter (· < 2^k) ⊆ range (2^k) from
        fun _ h => mem_range.mpr (mem_filter.mp h).2)
  have hu : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
    Nat.factorization_prod_pow_eq_self hn.ne'
  unfold tauDiv
  rw [Nat.card_divisors hn.ne',Nat.cast_prod,← prod_pow]
  apply le_trans (b:=∏ p ∈ n.primeFactors, g p * (p:ℝ)^n.factorization p)
  · refine prod_le_prod (fun _ _ => by positivity) fun p h => ?_
    rw [Nat.cast_add,Nat.cast_one]
    exact he _ _ (Nat.prime_of_mem_primeFactors h).two_le
  have h1 : ∏ p ∈ n.primeFactors, (p:ℝ) ^ n.factorization p = n := by exact_mod_cast hu
  rw [prod_mul_distrib,h1]
  exact mul_le_mul_of_nonneg_right hg (by positivity)

/-- One common constant for elementary divisor bounds. -/
def divBudget : ℝ := (tau_subpoly 400).choose ^ (1/200:ℝ)

lemma divBudget_one : 1 ≤ divBudget :=
  Real.one_le_rpow (tau_subpoly 400).choose_spec.1 (by norm_num)
lemma divBudget_pos : 0 < divBudget := zero_lt_one.trans_le divBudget_one

lemma tau_square {n : ℕ} (hn : 0 < n) :
    tauDiv n ^ 2 ≤ divBudget * (n:ℝ) ^ (1/200:ℝ) := by
  obtain ⟨h1,h2⟩ := (tau_subpoly 400).choose_spec
  have h := Real.rpow_le_rpow (pow_nonneg (tauDiv_pos hn).le _) (h2 n hn)
    (show (0:ℝ) ≤ 1/200 by norm_num)
  rw [Real.mul_rpow (zero_le_one.trans h1) (by positivity),← Real.rpow_natCast_mul
    (tauDiv_pos hn).le,show ((400:ℕ):ℝ)*(1/200:ℝ) = ↑(2:ℕ) by norm_num,
    Real.rpow_natCast] at h
  exact h

def alpha : ℝ := 3/32

lemma min_mix {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    min x y ≤ x^(1-alpha)*y^alpha := by
  let m := min x y
  have hm := lt_min hx hy
  have e : m = m^(1-alpha)*m^alpha := by rw [← Real.rpow_add hm];simp [m]
  exact e.trans_le (mul_le_mul
    (Real.rpow_le_rpow hm.le (min_le_left ..) (by norm_num [alpha]))
    (Real.rpow_le_rpow hm.le (min_le_right ..) (by norm_num [alpha]))
    (by positivity) (by positivity))

lemma sectorCost_le {W : ℝ} {d Z : ℕ} (hd : 0 < d) (hw : 0 < W)
    (hZ : (Z:ℝ) ≤ W) (D : ℕ) :
    sectorCost D Z d ≤ divBudget * D * W^(1-alpha)*(d:ℝ)^(-(9/10):ℝ) := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hh : (1:ℝ) ≤ d := by exact_mod_cast hd
  have he := ((min_le_min hZ (le_refl (d:ℝ))).trans (min_mix hw hd'))
  have ht := tau_square hd
  unfold sectorCost
  rw [div_le_iff₀ hd']
  apply le_trans (mul_le_mul (mul_le_mul_of_nonneg_right ht (by positivity)) he
    (by positivity) (by have := divBudget_pos;positivity))
  have hi : (d:ℝ)^(1/200:ℝ)*(d:ℝ)^alpha ≤ (d:ℝ)^(-(9/10):ℝ)*d := by
    conv_rhs => rhs;rw [← Real.rpow_one (d:ℝ)]
    rw [← Real.rpow_add hd',← Real.rpow_add hd']
    exact Real.rpow_le_rpow_of_exponent_le hh (by norm_num [alpha])
  have := divBudget_pos
  linarith only [mul_le_mul_of_nonneg_left hi (by positivity :
    0 ≤ divBudget*D*W^(1-alpha))]

end Runner
