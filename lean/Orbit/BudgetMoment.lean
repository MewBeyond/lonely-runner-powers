import Orbit.DivisorSquare

noncomputable section
open Finset
namespace Runner

def divisorSum := ∑' n : ℕ, (n:ℝ)^(-(207/200):ℝ)
def delayBudget : ℝ := 1 + divBudget^7*2^22*divisorSum

variable {k Z : ℝ} {n : ℕ} {S T : Finset ℕ}

lemma divisorSum_nn : 0 ≤ divisorSum := tsum_nonneg fun _ => by positivity
lemma delayBudget_one : 1 ≤ delayBudget := by
  have := divBudget_pos
  have := divisorSum_nn
  unfold delayBudget
  exact le_add_of_nonneg_right (by positivity)
lemma delayBudget_pos : 0 < delayBudget := zero_lt_one.trans_le delayBudget_one

lemma surcharge_sum (hn : 0 < n) (h : n.divisors ⊆ T) (γ : ℝ) :
    surcharge γ n = ∑ d ∈ T, bit (d ∣ n)*(d:ℝ)^(-γ) := by
  simp_rw [bit_mul]
  rw [← sum_filter]
  have e : T.filter (· ∣ n) = n.divisors := by
    ext x
    rw [mem_filter]
    exact ⟨fun g => Nat.mem_divisors.mpr ⟨g.2,hn.ne'⟩,fun g =>
      ⟨h g,(Nat.mem_divisors.mp g).1⟩⟩
  rw [e]; rfl

lemma surcharge_estimate (hs : PosSet S) (hk : 0 < k) (hn : (S.card:ℝ) ≤ k)
    (hz : 0 < Z) :
    ∑ ij ∈ lowPairs k Z S, surcharge (157/200) (red ij.1 ij.2) ≤
      2^22*k^2*Z^(1/2:ℝ)*divisorSum := by
  let T := (lowPairs k Z S).biUnion fun p => (red p.1 p.2).divisors
  have ht (d : ℕ) (h : d ∈ T) : 0 < d := by
    obtain ⟨p,-,g⟩ := mem_biUnion.mp h
    exact Nat.pos_of_mem_divisors g
  have he (p : ℕ × ℕ) (h : p ∈ lowPairs k Z S) :
      surcharge (157/200) (red p.1 p.2) =
        ∑ d ∈ T, bit (d ∣ red p.1 p.2)*(d:ℝ)^(-(157/200):ℝ) :=
    surcharge_sum (red_pos (hs _ (mem_product.mp (mem_filter.mp h).1).1) _)
      (fun _ g => mem_biUnion.mpr ⟨p,h,g⟩) _
  rw [sum_congr rfl he,sum_comm]
  have hm := Real.summable_nat_rpow.mpr (show -(207/200:ℝ) < -1 by norm_num)
  apply le_trans _ (mul_le_mul_of_nonneg_left (hm.sum_le_tsum T
    (by intros; positivity)) (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun d hd => ?_
  have h := ht d hd
  rw [← sum_mul]
  apply le_trans (mul_le_mul_of_nonneg_right (column_rate hs hk hn hz h) (by positivity))
  rw [mul_assoc (2^22*k^2*Z^(1/2:ℝ)),← Real.rpow_add (by positivity : (0:ℝ) < d),
    show -(1/4:ℝ) + -(157/200) = -(207/200) by norm_num]

lemma delay_moment (hs : PosSet S) (hk : 0 < k) (hn : (S.card:ℝ) ≤ k)
    (hz : 0 < Z) :
    ∑ p ∈ lowPairs k Z S, delay (red p.1 p.2)^8 ≤
      delayBudget*k^2*Z^(1/2:ℝ) := by
  have := divBudget_pos
  apply le_trans (sum_le_sum (fun _ g => delay_eighth
    (red_pos (hs _ (mem_product.mp (mem_filter.mp g).1).1) _)))
  rw [← mul_sum]
  apply le_trans (mul_le_mul_of_nonneg_left (surcharge_estimate hs hk hn hz) (by positivity))
  unfold delayBudget
  linarith only [show 0 ≤ k^2*Z^(1/2:ℝ) by positivity]
end Runner
