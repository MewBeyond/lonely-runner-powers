import Orbit.StableBudget

noncomputable section
open Finset
namespace Runner
namespace Rational.Profile

variable {A : Profile} {F : Frame} {H : ℝ} {m : ℕ → ℕ}

lemma Budget.determinant (hb : A.Budget F H m) (p : ℕ) (hp : p ∈ A.I) :
    Real.log ((A.α p).2.natAbs) ≤ unitCost A.a H A.T := by
  rw [Int.cast_natAbs,Int.cast_abs]
  have h : 0 < |((A.α p).2:ℝ)| := abs_pos.mpr (by exact_mod_cast A.distinct p hp)
  apply (Real.log_le_log h (F.mark_bound _)).trans
  rw [Real.log_mul F.mark_pos.ne' (F.len_pos (A.distinct p hp)).ne']
  change F.height mark + F.height _ ≤ _
  unfold unitCost
  linarith only [hb.markHeight,hb.small p hp,
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) A.a) (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))]

lemma Budget.line (hb : A.Budget F H m) (p : ℕ) (hp : p ∈ A.I) :
    A.T*(∑ q ∈ A.tagged p, A.w q) ≤ unitCost A.a H A.T := by
  have ht := (filter_subset (fun q => wedge (A.α q) (A.α p)=0) A.I)
  have hv (q : ℕ) (hq : q ∈ A.tagged p) : q^m q ∣ (A.α p).2.natAbs := by
    rw [← same_line (A.prim q (ht hq)) (A.prim p hp) (mem_filter.mp hq).2]
    simpa only [Int.natAbs_pow,Int.natAbs_natCast] using
      Int.natAbs_dvd_natAbs.mpr (hb.divide q (ht hq))
  rw [mul_sum]
  refine le_trans ?_ ((charge_le (Int.natAbs_pos.mpr (A.distinct p hp))
    (fun q h => A.prime q (ht h)) hv).trans (hb.determinant p hp))
  apply sum_le_sum
  intro q hq
  rw [hb.exactMass q (ht hq)]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by have := A.order;omega))
    (Real.log_nonneg (by exact_mod_cast (A.prime q (ht hq)).pos))

lemma Budget.weight_le (hb : A.Budget F H m) (hp : P) :
    A.weight ≤ 3*unitCost A.a H A.T := by
  by_cases hs : A.Stable
  · exact stable_weight hp hb hs
  have hr := reserve (a:=A.a) hb.nonneg A.span
  rw [Stable] at hs
  by_cases hw : A.mass ≤ A.weight
  · have ht := fun e => hs ⟨hw,e⟩
    change ¬ (∀ p ∈ A.I, 2*(∑ q ∈ A.tagged p, A.w q) ≤ A.mass + A.weight) at ht
    push Not at ht
    obtain ⟨p,hi,h⟩ := ht
    have ht := mul_le_mul_of_nonneg_left A.span
      (sum_nonneg (s:=A.tagged p) (f:=A.w)
        (fun q hq => A.nonneg q (mem_filter.mp hq).1))
    linarith only [ht,h,hb.line p hi,A.mass_bounds.1,A.weight_nn]
  exact le_trans (le_of_not_ge hw) (A.mass_bounds.2.trans hr)

end Rational.Profile
end Runner
