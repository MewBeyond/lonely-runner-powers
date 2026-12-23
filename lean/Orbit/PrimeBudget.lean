import Orbit.PrimeTotal

noncomputable section
open Finset
namespace Runner

lemma prod_mono_set {ι : Type*} {a b : Finset ι} (ha : a ⊆ b)
    {f : ι → ℝ} (hf : ∀ i ∈ b, 1 ≤ f i) :
    ∏ i ∈ a, f i ≤ ∏ i ∈ b, f i := by
  classical
  have hp : 0 ≤ ∏ i ∈ a, f i :=
    prod_nonneg fun i hi => zero_le_one.trans (hf i (ha hi))
  have hq : 1 ≤ ∏ i ∈ b \ a, f i :=
    (prod_const_one (s:=b \ a) (M:=ℝ)).symm.trans_le
      (prod_le_prod (fun _ _ => zero_le_one) fun i hi => hf i (mem_sdiff.mp hi).1)
  rw [← prod_sdiff ha]
  exact le_mul_of_one_le_left hp hq

lemma waste_nn (p : ℕ) : 0 ≤ waste p := by
  unfold waste tUp
  have := ps_nn p
  split <;> positivity

lemma price_ge (p : ℕ) : 1 ≤ price p := by
  unfold price
  split
  · exact (price_good ‹_›).1
  exact le_rfl

lemma price_prod (s : Finset ℕ) : ∏ p ∈ s, price p ≤ 2^20 := by
  have a : ∏ p ∈ small, price p = ∏ p ∈ small, (costN p:ℝ)/10000 :=
    prod_congr rfl fun p hp => if_pos hp
  rw [prod_div_distrib,prod_const,small_card,← Nat.cast_prod] at a
  have b : ∏ p ∈ s, price p = ∏ p ∈ s ∩ small, price p := by
    refine (prod_subset inter_subset_left ?_).symm
    intro p hp hn
    rw [price,if_neg (fun h => hn (mem_inter.mpr ⟨hp,h⟩))]
  rw [b]
  refine (prod_mono_set inter_subset_right (fun p _ => price_ge p)).trans ?_
  rw [a,div_le_iff₀ (by norm_num)]
  have hc := (Nat.cast_le (α:=ℝ)).mpr costs
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at hc
  exact hc

lemma waste_small : ∑ p ∈ small, waste p < 7/100 := by
  have h : (∑ p ∈ small, waste p) =
      ∑ p ∈ small, ((testN p:ℝ)^3/(1000000^3)) := by
    refine sum_congr rfl fun p hp => ?_
    rw [waste,if_pos hp,tUp,div_pow]
  rw [h,← sum_div]
  have hc := (Nat.cast_lt (α:=ℝ)).mpr wastes
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_sum,Nat.cast_ofNat] at hc
  linarith only [hc]

lemma deletion_budget {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) :
    ∑ p ∈ s, (waste p + waste p) ≤ 28/100 := by
  have h : (∑ p ∈ s, waste p) ≤ ∑ p ∈ s ∪ small, waste p :=
    sum_le_sum_of_subset_of_nonneg subset_union_left (fun i _ _ => waste_nn i)
  have hit : ∀ p ∈ (s ∪ small) \ small, p ∈ s ∧ p ∉ small := by
    intro p hp
    obtain ⟨hu,hn⟩ := mem_sdiff.mp hp
    exact ⟨(mem_union.mp hu).resolve_right hn, hn⟩
  have hm := prime_tail (s:=(s ∪ small) \ small) (fun p hp => hs p (hit p hp).1)
    (disjoint_left.mpr fun p hp => (hit p hp).2)
  have hn : (∑ p ∈ (s ∪ small) \ small, waste p) =
      156/100 * ∑ p ∈ (s ∪ small) \ small, ps p := by
    rw [mul_sum]
    exact sum_congr rfl fun p hp => by rw [waste,if_neg (hit p hp).2]
  rw [← sum_sdiff (show small ⊆ s ∪ small from subset_union_right),hn] at h
  rw [sum_add_distrib]
  linarith only [hm,h,waste_small]

def densityCost (p : ℕ) := (p:ℝ)/((p-1:ℕ):ℝ)

lemma density_total : ∏ p ∈ small, densityCost p ≤ 45/4 := by
  have h : 0 < ∏ p ∈ small, ((p-1:ℕ):ℝ) :=
    prod_pos fun p hp => by
      have hi := (small_mem.mp hp).1.one_lt
      exact_mod_cast (show 0 < p-1 by omega)
  unfold densityCost
  rw [prod_div_distrib,div_le_div_iff₀ h (by norm_num)]
  have hi := (Nat.cast_le (α:=ℝ)).mpr densities
  simp only [Nat.cast_mul,Nat.cast_prod,Nat.cast_ofNat] at hi
  linarith only [hi]

end Runner
