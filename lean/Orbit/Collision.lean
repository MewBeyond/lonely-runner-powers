import Orbit.Active

noncomputable section
open Finset
namespace Runner
namespace Trio.World
variable {A : World} {i j : ℕ}

lemma close_views (hi : i ∈ A.S) (hj : j ∈ A.S) (hh : (high i j:ℝ) ≤ A.R)
    (s : ℝ) (a b : Bool) :
    correlate (A.view s a i) (A.view s b j) ≤ level/A.k/high i j := by
  have hg : 4*A.width*(high i j:ℝ) < 1 := by
    have hu := A.kpos
    rw [width]
    field_simp
    linarith only [A.Rk,mul_le_mul_of_nonneg_left hh level_pos.le]
  exact (close_pair (A.speeds _ hi) (A.speeds _ hj) A.wpos hg _ _).trans_eq
    (by rw [width];ring)

lemma close_active (hi : i ∈ A.S) (hj : j ∈ A.S) (hh : (high i j:ℝ) ≤ A.R) (s : ℝ) :
    correlate (A.lit s i) (A.lit s j) ≤ 4*level/A.k*(1/(high i j:ℝ)) := by
  have H (a b) := read ((A.view_ok s a i).mul (A.view_ok s b j))
  have h := (read ((lit_ok hi s).mul (lit_ok hj s))).le
    (((H false false).add (H false true)).add ((H true false).add (H true true)))
    fun x => by
      refine (mul_le_mul (A.lit_le s i x) (A.lit_le s j x) (bit_nn _)
        (add_nonneg (bit_nn _) (bit_nn _))).trans ?_
      exact le_of_eq (by ring)
  have u := close_views hi hj hh s
  exact h.trans ((add_le_add (add_le_add (u false false) (u false true))
    (add_le_add (u true false) (u true true))).trans_eq (by ring))

def conflict (A : World) (s : ℝ) (i j : ℕ) : Signal :=
  fun x => A.lit s i x * A.lit s j x

def pairs (A : World) (s : ℝ) : Signal :=
  fun x => ∑ i ∈ A.S, ∑ j ∈ A.between i, A.conflict s i j x

def pairMass (A : World) (s : ℝ) :=
  ∑ i ∈ A.S, ∑ j ∈ A.between i, mean (A.conflict s i j)

lemma pairs_read (A : World) (s : ℝ) : Reads (A.pairs s) (A.pairMass s) :=
  Reads.sum (F:=fun i x => ∑ j ∈ A.between i, A.conflict s i j x)
    (fun _ hi => Reads.sum (F:=A.conflict s _) fun _ hj =>
      read ((lit_ok hi s).mul (lit_ok (between_iff.mp hj).1 s)))

lemma pairs_nn (A : World) (s : ℝ) (x : ℝ) : 0 ≤ A.pairs s x :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (bit_nn _) (bit_nn _)

lemma orient (A : World) (s : ℝ) :
    2*A.pairMass s =
      ∑ i ∈ A.S, ∑ j ∈ A.S,
        (bit (j ∈ A.between i)+bit (i ∈ A.between j))*mean (A.conflict s i j) := by
  have h (i : ℕ) : ∑ j ∈ A.between i, mean (A.conflict s i j) =
      ∑ j ∈ A.S, bit (j ∈ A.between i) * mean (A.conflict s i j) := by
    have he : A.between i = A.S.filter (· ∈ A.between i) := by
      rw [filter_mem_eq_inter]
      exact (inter_eq_right.mpr (show A.between i ⊆ A.S from filter_subset ..)).symm
    conv_lhs => rw [he]
    simp only [sum_filter,bit_mul]
  have ht (i j : ℕ) : mean (A.conflict s i j) = mean (A.conflict s j i) :=
    correlate_symm ..
  unfold pairMass
  simp_rw [h,add_mul,sum_add_distrib]
  rw [two_mul]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => congrArg (_ * ·) (ht j i)

lemma oriented_cost (hi : i ∈ A.S) (hj : j ∈ A.S) (s : ℝ) :
    (bit (j ∈ A.between i)+bit (i ∈ A.between j))*mean (A.conflict s i j) ≤
      (if (A.B:ℝ) < high i j then 4*level/A.k*(1/(high i j:ℝ)) else 0) := by
  by_cases P : j ∈ A.between i
  · obtain ⟨-,hlt,hu,hm⟩ := between_iff.mp P
    have Q : i ∉ A.between j := fun g => hlt.asymm (between_iff.mp g).2.1
    rw [if_pos hu,bit_on P,bit_off Q,add_zero,one_mul]
    exact close_active hi hj hm s
  rw [bit_off P,zero_add]
  by_cases Q : i ∈ A.between j
  · obtain ⟨-,-,hu,hm⟩ := between_iff.mp Q
    rw [high_swap] at hu hm
    rw [if_pos hu,bit_on Q,one_mul]
    exact close_active hi hj hm s
  rw [bit_off Q,zero_mul]
  split
  · unfold level; positivity
  exact le_rfl

lemma collision_bound (A : World) (s : ℝ) : A.pairMass s ≤ collision := by
  have h1 : 2*A.pairMass s ≤ ∑ _i ∈ A.S, 2*collision/A.k := by
    rw [orient]
    refine sum_le_sum fun i hi => le_trans (sum_le_sum (fun j hj => oriented_cost hi hj s)) ?_
    rw [← sum_filter,← mul_sum]
    have g := mul_le_mul_of_nonneg_right (A.nearTail _ hi)
      (show (0:ℝ) ≤ 2/A.k by positivity)
    unfold remote at g
    convert g using 1 <;> ring
  rw [sum_const,nsmul_eq_mul,A.size,mul_div_cancel₀ _ A.kpos.ne'] at h1
  linarith

end Trio.World
end Runner
