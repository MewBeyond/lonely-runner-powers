import Orbit.BudgetMoment

noncomputable section
open Finset
namespace Runner
/-- Sum of the two endpoint weights. -/
def pairDelay (p : ℕ × ℕ) := delay (red p.2 p.1) + delay (red p.1 p.2)
def meanBudget : ℝ := 2*(1+delayBudget)

variable {k Z : ℝ} {S : Finset ℕ} {p : ℕ × ℕ}

lemma delay_nn (m : ℕ) : 0 ≤ delay m := surcharge_nn _ _
lemma pairDelay_nn (p : ℕ × ℕ) : 0 ≤ pairDelay p := add_nonneg (delay_nn _) (delay_nn _)
lemma pairDelay_two (hs : PosSet S) (h : p ∈ S ×ˢ S) : 2 ≤ pairDelay p := by
  obtain ⟨u,v⟩ := mem_product.mp h
  rw [pairDelay,show (2:ℝ)=1+1 by norm_num]
  exact add_le_add (delay_one (red_pos (hs _ v) _)) (delay_one (red_pos (hs _ u) _))
lemma meanBudget_pos : 0 < meanBudget := by
  have := delayBudget_pos;unfold meanBudget;positivity

lemma mean_from_eight {ι : Type*} {I : Finset ι} {f : ι → ℝ}
    (hz : 0 < Z) (hn : (I.card:ℝ) ≤ k^2)
    (hf : ∀ i ∈ I, 0 ≤ f i)
    (he : ∑ i ∈ I, f i ^ 8 ≤ delayBudget*k^2*Z^(1/2:ℝ)) :
    ∑ i ∈ I, f i ≤ (1+delayBudget)*k^2*Z^(1/16:ℝ) := by
  let T := Z^(1/16:ℝ)
  have hp : 0 < T := by unfold T;positivity
  have hT : Z^(1/2:ℝ) = T^8 := by
    unfold T
    rw [← Real.rpow_mul_natCast hz.le]
    norm_num
  rw [hT] at he
  have ht : (∑ i ∈ I, f i)*T^7 ≤ ∑ i ∈ I, (T^8+f i^8) := by
    rw [sum_mul]
    refine sum_le_sum fun i h => ?_
    have hg := hf i h
    rcases le_total (f i) T with e|e
    · apply le_trans (mul_le_mul_of_nonneg_right e (by positivity))
      linarith only [show 0 ≤ f i ^ 8 by positivity]
    apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le e 7) hg)
    linarith only [show 0 ≤ T^8 by positivity]
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at ht
  apply le_of_mul_le_mul_right _ (by positivity : 0 < T^7)
  change _ ≤ (1+delayBudget)*k^2*T*T^7
  linarith only [ht,he,mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ T^8)]

lemma lowPairs_rev (k Z : ℝ) (S : Finset ℕ) : rev (lowPairs k Z S) = lowPairs k Z S := by
  ext ⟨i,j⟩
  simp only [mem_rev,lowPairs,mem_filter,mem_product,Prod.swap_prod_mk,high,max_comm (red i j)]
  tauto

lemma lowPairs_card (k Z : ℝ) (S : Finset ℕ) (hn : (S.card:ℝ) ≤ k) :
    ((lowPairs k Z S).card:ℝ) ≤ k^2 := by
  apply le_trans (Nat.cast_le.mpr (card_le_card (lowPairs_subset k Z S)))
  rw [card_product,Nat.cast_mul,← pow_two]
  exact pow_le_pow_left₀ (by positivity) hn 2

lemma delay_mean (hs : PosSet S) (hk : 0 < k) (hn : (S.card:ℝ) ≤ k)
    (hz : 0 < Z) :
    ∑ p ∈ lowPairs k Z S, pairDelay p ≤ meanBudget*k^2*Z^(1/16:ℝ) := by
  have g := mean_from_eight hz (lowPairs_card k Z S hn) (fun _ _ => delay_nn _)
    (delay_moment hs hk hn hz)
  unfold pairDelay meanBudget
  have h := sum_rev (lowPairs k Z S) (fun p => delay (red p.1 p.2))
  rw [lowPairs_rev] at h
  rw [sum_add_distrib]
  simp only [Prod.fst_swap,Prod.snd_swap] at h
  linarith only [g,h]
end Runner
