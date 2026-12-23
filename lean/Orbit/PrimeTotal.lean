import Orbit.PowerTail

noncomputable section
open Finset
namespace Runner

lemma one_add_sum_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h : ∀ i ∈ s, 0 ≤ f i) : 1 + (∑ i ∈ s, f i) ≤ ∏ i ∈ s, (1+f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hn : ∀ j ∈ s, 0 ≤ f j := fun j hj => h j (mem_insert_of_mem hj)
    have hp := h i (mem_insert_self i s)
    rw [sum_insert hi,prod_insert hi]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (ih hn) (by linarith))
    linarith only [mul_nonneg hp (sum_nonneg hn)]

lemma prod_correction :
    (∏ p ∈ small, (1-ps p)) * (360288439/100000000) < 10447/10000 := by
  have h : ∏ p ∈ small, (1-ps p) ≤ ∏ p ∈ small, ((100000000-lowN p:ℕ):ℝ)/100000000 := by
    apply prod_le_prod
    · intro p hp
      exact sub_nonneg.mpr (ps_lt (small_mem.mp hp).1).le
    intro p hp
    have hl := ps_small hp
    obtain ⟨-,-,-,-,-,-,-,-,hr,-⟩ := tests p hp
    rw [Nat.cast_sub hr.le,Nat.cast_ofNat]
    unfold pLo at hl
    linarith
  rw [prod_div_distrib,prod_const,small_card,← Nat.cast_prod] at h
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right h (by norm_num : (0:ℝ) ≤ 360288439/100000000)) ?_
  have h0 := (Nat.cast_lt (α:=ℝ)).mpr corrections
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at h0
  linarith only [h0]

lemma euler_bound {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) :
    ∏ p ∈ s, (1-ps p)⁻¹ ≤ 360288439/100000000 := by
  let f : ℕ →* ℝ :=
    { toFun := ps
      map_one' := by simp [ps]
      map_mul' := fun i j => by
        dsimp only [ps]
        rw [Nat.cast_mul,Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)] }
  have h := EulerProduct.prod_filter_prime_geometric_eq_tsum_factoredNumbers
    (f:=f) summable_ps s
  rw [filter_true_of_mem hs] at h
  exact h.trans_le ((summable_ps.tsum_subtype_le ps _ ps_nn).trans tsum_ps)

lemma prime_tail {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) (hd : Disjoint s small) :
    ∑ p ∈ s, ps p < 447/10000 := by
  have he := euler_bound (s:=s ∪ small) (by
    intro p hp
    rcases mem_union.mp hp with h|h
    · exact hs p h
    · exact (small_mem.mp h).1)
  have h0 : 0 < ∏ p ∈ small, (1-ps p) :=
    prod_pos fun p hp => sub_pos.mpr (ps_lt (small_mem.mp hp).1)
  rw [prod_union hd,prod_inv_distrib (s:=small), ← div_eq_mul_inv,div_le_iff₀ h0,mul_comm] at he
  have ha : (1 + ∑ p ∈ s, ps p) < 10447/10000 := by
    refine (one_add_sum_prod s ps (fun p _ => ps_nn p)).trans_lt
      (lt_of_le_of_lt ?_ (he.trans_lt prod_correction))
    apply prod_le_prod
    · intro p _
      linarith [ps_nn p]
    intro p hp
    rw [← one_div, le_div_iff₀ (sub_pos.mpr (ps_lt (hs p hp)))]
    linarith only [sq_nonneg (ps p)]
  linarith

end Runner
