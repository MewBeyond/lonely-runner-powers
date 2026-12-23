import Orbit.LongTurn

noncomputable section
open Finset
namespace Runner

variable {P : Finset ℕ} {V R : ℝ} {N b : ℕ}

def lane (P : Finset ℕ) (N : ℕ) (R : ℝ) (b : ℕ) :=
  corridor N (R*b) ((range N).filter (quiet P b))

def lanes (P : Finset ℕ) (N : ℕ) (R V : ℝ) :=
  corridor N (R*V) ((range N).filter (rich P)) ∪
    ⋃ b ∈ (spans V).filter (· ∣ N), lane P N R b

lemma lane_cost (hp : Primes P) (hj : 0 < invMass P)
    (hN : 0 < N) (hd : ∀ p ∈ P, p ∣ N) (hr : 0 ≤ R) (hb : 0 < b) (h : b ∣ N) :
    area (lane P N R b) ≤ 128*R/invMass P + bit (atypical P b)*(2*R) := by
  refine (corridor_upper hN (mul_nonneg hr (Nat.cast_nonneg b)) _).trans ?_
  by_cases ht : atypical P b
  · rw [bit_on ht,one_mul]
    have he : ((((range N).filter (quiet P b)).card):ℝ) ≤ (N:ℝ)/b := by
      rw [← sum_dvd hb h,sum_bit]
      exact_mod_cast card_le_card (show (range N).filter (quiet P b) ⊆ (range N).filter (b ∣ ·) from
        fun _ h0 => mem_filter.mpr ⟨(mem_filter.mp h0).1,(mem_filter.mp h0).2.1⟩)
    apply le_trans (mul_le_mul_of_nonneg_right he (by positivity))
    field_simp
    nlinarith
  rw [bit_off ht,zero_mul,add_zero]
  apply le_trans (mul_le_mul_of_nonneg_right (typical_count hp hd hj hb h ht)
    (by positivity))
  field_simp
  linarith

lemma lanes_cost (hp : Primes P) (hj : 0 < invMass P)
    (hN : 0 < N) (hd : ∀ p ∈ P, p ∣ N) (hr : 0 ≤ R) (hv : cycleLen P ≤ V) :
    area (lanes P N R V) ≤ 512*R*V/invMass P := by
  have h0 := (Nat.cast_nonneg (cycleLen P)).trans hv
  have hu : area (corridor N (R*V) ((range N).filter (rich P))) ≤
      128*R*V/invMass P := by
    refine (corridor_upper hN (mul_nonneg hr h0) _).trans ?_
    apply le_trans (mul_le_mul_of_nonneg_right (rich_count hp hd hj) (by positivity))
    field_simp
    linarith
  let cost := fun b => 128*R/invMass P + bit (atypical P b)*(2*R)
  apply le_trans (area_union ..)
  apply le_trans (add_le_add hu (area_biUnion ..))
  have h1 : ∑ b ∈ (spans V).filter (· ∣ N), area (lane P N R b) ≤ ∑ b ∈ spans V, cost b := by
    apply le_trans (b:=∑ b ∈ (spans V).filter (· ∣ N), cost b)
    · refine sum_le_sum fun b g => ?_
      obtain ⟨hb,hb'⟩ := mem_filter.mp g
      exact lane_cost hp hj hN hd hr ((mem_spans h0).mp hb).1 hb'
    apply sum_le_sum_of_subset_of_nonneg (filter_subset ..)
    intro b _ _
    have := bit_nn (atypical P b)
    unfold cost
    positivity
  apply le_trans (add_le_add le_rfl h1)
  unfold cost
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← sum_mul,sum_bit]
  apply le_trans (add_le_add le_rfl (add_le_add
    (mul_le_mul_of_nonneg_right (spans_card h0) (by positivity))
    (mul_le_mul_of_nonneg_right (atypical_count hp hj hv) (by positivity))))
  field_simp
  linarith

lemma mem_lanes {t : ℝ} {n : ℤ} (hN : 0 < N) (hr : 0 ≤ R)
    (hv : 0 ≤ V) (hb : 0 < b) (hu : (b:ℝ) ≤ V) (hd : b ∣ N)
    (h : (b:ℤ) ∣ n) (he : |N*t-n| ≤ R*b) :
    t ∈ lanes P N R V := by
  obtain ⟨i,hi,m,hm⟩ := normalize_node hN n
  by_cases h0 : rich P i
  · exact .inl (corridor_mem hN (mem_filter.mpr ⟨hi,h0⟩) ⟨m,hm⟩
      (he.trans (mul_le_mul_of_nonneg_left hu hr)))
  have h1 : (b:ℤ) ∣ N := by exact_mod_cast hd
  have h2 : b ∣ i := by
    rw [hm] at h
    exact_mod_cast (dvd_add_left (dvd_mul_of_dvd_left h1 m)).mp h
  apply Or.inr
  exact Set.mem_iUnion₂.mpr ⟨b,mem_filter.mpr ⟨(mem_spans hv).mpr ⟨hb,hu⟩,hd⟩,
    corridor_mem hN (mem_filter.mpr ⟨hi,h2,h0⟩) ⟨m,hm⟩ he⟩

end Runner
