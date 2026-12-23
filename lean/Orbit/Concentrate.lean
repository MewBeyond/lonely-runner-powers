import Orbit.Plateau

noncomputable section
open Finset
namespace Runner

def middle (h a b : ℝ) (S : Finset ℕ) :=
  S.filter (fun v => 1/2-a ≤ cap h v ∧ cap h v ≤ 1/2+b)
def midFrac (k h a b : ℝ) (S : Finset ℕ) := ((middle h a b S).card:ℝ)/k

def widthJ (j : ℕ) (a b : ℝ) :=
  3*(1/a+1/b)^2 + (64/5)*(j+1)*(1+1/(2*a))^2

variable {k h x a b : ℝ} {j v : ℕ} {S T U : Finset ℕ}

lemma block_nn (hk : 0 < k) (hh : 0 < h) (hs : PosSet S) : 0 ≤ blockTax k h S :=
  sum_nonneg fun v hv => sum_nonneg fun w hw => paid_nn hk hh (hs v hv) (hs w hw)

lemma Midway.split_blocks (M : Midway k h S) :
    blockTax k h (lifted h S) + blockTax k h (solid h S) ≤ blockTax k h S := by
  have hs : lifted h S ⊆ S := filter_subset ..
  have ht : solid h S ⊆ S := filter_subset ..
  have hd : Disjoint (lifted h S) (solid h S) := disjoint_left.mpr fun v hv hw =>
    (mem_filter.mp hv).2.2.ne (mem_filter.mp hw).2
  have g {U : Finset ℕ} (hu : U ⊆ S) : blockTax k h U ≤ ∑ v ∈ U, ∑ w ∈ S, paid k h v w :=
    sum_le_sum fun v hv => sum_le_sum_of_subset_of_nonneg hu fun w hw _ =>
      paid_nn M.kpos M.width (M.pos v (hu hv)) (M.pos w hw)
  refine (add_le_add (g hs) (g ht)).trans ?_
  rw [← sum_union hd]
  exact sum_le_sum_of_subset_of_nonneg (union_subset hs ht) fun v hv _ =>
    sum_nonneg fun w hw => paid_nn M.kpos M.width (M.pos v hv) (M.pos w hw)

lemma Midway.mid_le (M : Midway k h S) (a b : ℝ) : midFrac k h a b S ≤ 1 := by
  rw [midFrac,div_le_iff₀ M.kpos,one_mul,← M.num]
  exact Nat.cast_le.mpr (card_filter_le ..)

lemma mid_bit (ha : 0 < a) (hb : 0 < b) (hx : x ≤ 1) :
    1-bit (1/2-a ≤ x ∧ x ≤ 1/2+b) ≤
      (1/a+1/b)*(if 1/2 < x ∧ x < 1 then x-1/2 else 0) +
        (1+1/(2*a))*bit (x = 1) - (x-1/2)/a := by
  by_cases h : x = 1
  · rw [bit_on h,if_neg (fun g => g.2.ne h),h,mul_zero,zero_add,mul_one]
    have h0 := bit_nn (1/2-a ≤ (1:ℝ) ∧ (1:ℝ) ≤ 1/2+b)
    have g : 1+1/(2*a)-((1:ℝ)-1/2)/a = 1 := by ring
    rw [g];linarith
  rw [bit_off h,mul_zero,add_zero]
  rcases le_total x (1/2) with l|l
  · rw [if_neg (fun g => g.1.not_ge l),mul_zero,zero_sub,← neg_div]
    by_cases g : 1/2-a ≤ x
    · rw [bit_on (And.intro g (by linarith : x ≤ 1/2+b)),le_div_iff₀ ha];linarith
    rw [bit_off (fun z => g z.1),le_div_iff₀ ha];linarith
  have h0 : (if 1/2 < x ∧ x < 1 then x-1/2 else 0) = x-1/2 := by
    rcases l.eq_or_lt with e|e
    · rw [← e];simp
    rw [if_pos ⟨e,hx.lt_of_ne h⟩]
  rw [h0,show (1/a+1/b)*(x-1/2)-(x-1/2)/a = (x-1/2)/b by ring]
  by_cases g : x ≤ 1/2+b
  · rw [bit_on (And.intro (by linarith : 1/2-a ≤ x) g),le_div_iff₀ hb];linarith
  rw [bit_off (fun z => g z.2),le_div_iff₀ hb];linarith

lemma Midway.outside_middle (M : Midway k h S) (ha : 0 < a) (hb : 0 < b) :
    1-midFrac k h a b S ≤
      (1/a+1/b)*bump k h S + (1+1/(2*a))*plateau k h S := by
  have g := sum_le_sum (s:=S) fun v _ => mid_bit ha hb (cap_le h v)
  have e : (∑ v ∈ S, cap h v) = k/2 := by
    have h1 := M.total
    unfold flow pace at h1
    rw [← sum_div,div_eq_iff M.kpos.ne'] at h1
    linarith
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,sum_bit,sum_sub_distrib,
    sum_add_distrib,← mul_sum,← mul_sum,← sum_filter,sum_bit,← sum_div,
    sum_sub_distrib (s:=S),e,sum_const,nsmul_eq_mul,M.num] at g
  rw [show k/2 - k*(1/2) = 0 by ring,zero_div,sub_zero] at g
  unfold midFrac bump plateau
  rw [← sum_div]
  have hk := M.kpos
  unfold middle lifted solid
  field_simp
  field_simp at g
  linarith

lemma two_cost_sq {x y u v c t P Q : ℝ} (hc : 0 < c) (ht : 0 < t)
    (hx : x^2 ≤ c*P) (hy : y^2 ≤ t*Q) :
    (u*x+v*y)^2 ≤ (c*u^2+t*v^2)*(P+Q) := by
  have g := add_le_add (mul_le_mul_of_nonneg_right hx (sq_nonneg u))
    (mul_le_mul_of_nonneg_right hy (sq_nonneg v))
  have h0 : 2*u*x*(v*y) ≤ c*u^2*Q+t*v^2*P := by
    apply le_of_mul_le_mul_left _ (mul_pos hc ht)
    linarith only [sq_nonneg (c*u*y-t*v*x),
      mul_le_mul_of_nonneg_left hx (sq_nonneg (t*v)),
      mul_le_mul_of_nonneg_left hy (sq_nonneg (c*u))]
  linarith

lemma Midway.concentration (M : Midway k h S) (ha : 0 < a) (hb : 0 < b)
    (hj : sharpColor k j) :
    (1-midFrac k h a b S)^2 ≤ widthJ j a b * (blockTax k h S + fog) := by
  refine (pow_le_pow_left₀ (sub_nonneg.mpr (M.mid_le a b)) (M.outside_middle ha hb) 2).trans ?_
  refine (two_cost_sq (by norm_num) (by positivity) M.bump_bound (M.flat_bound hj)).trans ?_
  exact mul_le_mul_of_nonneg_left (by linarith only [M.split_blocks]) (by positivity)

end Runner
