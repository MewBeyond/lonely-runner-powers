import Orbit.CyclicPhase

noncomputable section
open Finset
namespace Runner
namespace Graphs
open scoped Pointwise

variable {n : ℕ} [NeZero n] {B : Finset (ZMod n)} {d : ZMod n}

lemma amp_pair_codes (B : Finset (ZMod n)) (r : ℕ) :
    (amp B r:ℂ) = ∑ x ∈ B ×ˢ B, phase r (x.1-x.2) := by rw [sum_product,amp_pairs]

lemma fourth_expand (B : Finset (ZMod n)) (d : ZMod n) (r : ℕ) :
    ((amp B r:ℂ)^2)*phase r d =
      ∑ x ∈ B ×ˢ B, ∑ y ∈ B ×ˢ B, phase r ((x.1-x.2)+(y.1-y.2)+d) := by
  rw [amp_pair_codes,sq]
  simp only [sum_mul,mul_sum,phase_add]
  rw [sum_comm]

lemma missing (hd : d ∉ four B) :
    ∑ r ∈ range n, (amp B r)^2*(phase r d).re = 0 := by
  have hu (x y : ZMod n × ZMod n) (hx : x ∈ B ×ˢ B) (hy : y ∈ B ×ˢ B) :
      (x.1-x.2)+(y.1-y.2)+d ≠ 0 := by
    intro h
    obtain ⟨a,b⟩ := mem_product.mp hx
    obtain ⟨c,e⟩ := mem_product.mp hy
    apply hd
    refine mem_add.mpr ⟨_,mem_sub.mpr ⟨_,b,_,a,rfl⟩,_,mem_sub.mpr ⟨_,e,_,c,rfl⟩,?_⟩
    linear_combination -h
  have ht : ∑ r ∈ range n, (amp B r:ℂ)^2*phase r d = 0 := by
    simp_rw [fourth_expand]
    rw [sum_comm]
    apply sum_eq_zero
    intro x hx
    rw [sum_comm]
    refine sum_eq_zero fun y hy => ?_
    rw [phase_total,if_neg (hu _ _ hx hy)]
  have hr := congrArg Complex.re ht
  rw [Complex.re_sum] at hr
  simp only [← Complex.ofReal_pow,Complex.re_ofReal_mul,Complex.zero_re] at hr
  exact hr

def large (B : Finset (ZMod n)) :=
  (range n).filter (fun r => (B.card:ℝ)^3 ≤ 16*n*amp B r)

lemma large_size (hb : B.Nonempty) :
    ((large B).card:ℝ) * B.card^2 ≤ 16*(n:ℝ)^2 := by
  have h := sum_le_sum (s:=large B) fun r h =>
    (show (B.card:ℝ)^3 ≤ 16*n*amp B r from (mem_filter.mp h).2)
  rw [sum_const,nsmul_eq_mul,← mul_sum] at h
  have ht : ∑ r ∈ large B, amp B r ≤ ∑ r ∈ range n, amp B r :=
    sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => amp_nn ..)
  rw [amp_sum] at ht
  apply le_of_mul_le_mul_right _
    (Nat.cast_pos (α:=ℝ) |>.mpr (card_pos.mpr hb))
  linarith only [h,mul_le_mul_of_nonneg_left ht (by positivity : (0:ℝ) ≤ 16*n)]

end Graphs
end Runner
