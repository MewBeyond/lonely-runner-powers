import Orbit.DenseExtract
import Orbit.Coloring

noncomputable section
open Finset
namespace Runner

def lightRows (r : ℝ) (R : Links) :=
  R.filter fun e => degree R e.1 ≤ r

def lightCols (r : ℝ) (R : Links) :=
  R.filter fun e => co e.1 e.2 ≤ r

variable {S : Finset ℕ} {E R : Links} {k r Z b c : ℝ} {i j : ℕ}

lemma light_total (h : R ⊆ S ×ˢ S) (hr : 0 ≤ r) :
    (∑ e ∈ R, bit (degree R e.1 ≤ r)) ≤ S.card*r := by
  rw [row_sum_links h (fun i _ => bit (degree R i ≤ r)),← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro i _
  rw [sum_const,nsmul_eq_mul]
  by_cases e : degree R i ≤ r
  · rw [bit_on e,mul_one];exact e
  rw [bit_off e,mul_zero];exact hr

lemma small_column (hs : PosSet S) (h : R ⊆ S ×ˢ S) (hn : (S.card:ℝ) ≤ k)
    (hk : 0 < k) (hz : 0 < Z) (hb : 0 < b) (hc : 0 < c)
    (g : (2^22)^4 * (c*Z) ≤ b^4)
    (H : ∀ i j, (i,j) ∈ R → co j i ≤ k*Z) :
    (∑ e ∈ R, bit (co e.1 e.2 ≤ k*c)) ≤ b*k^2 := by
  rw [sum_bit]
  apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity)
  have hb' : inBox 1 (k*c) (k*Z) (lightCols (k*c) R) := by
    rintro ⟨i,j⟩ hij
    obtain ⟨h1,h2⟩ := mem_filter.mp hij
    simp only [sub_self,zero_mul]
    obtain ⟨hi,hj⟩ := mem_product.mp (h h1)
    exact ⟨(co_pos (hs i hi) _).le,h2,(co_pos (hs j hj) _).le,H _ _ h1⟩
  refine (rect_bound hs hs ((filter_subset ..).trans h) hn hn
    (by positivity) (by positivity) hb').trans ?_
  linarith only [mul_le_mul_of_nonneg_right g (by positivity : 0 ≤ k^8)]

lemma not_good_bit {P Q A B : Prop} (h : ¬ (¬P ∧ ¬Q ∧ ¬A ∧ ¬B)) :
    1 ≤ bit P + bit Q + bit A + bit B := by
  have a := bit_nn P
  have b := bit_nn Q
  have c := bit_nn A
  have d := bit_nn B
  by_cases hp : P
  · linarith [bit_on hp]
  by_cases hq : Q
  · linarith [bit_on hq]
  by_cases ha : A
  · linarith [bit_on ha]
  have hb : B := by by_contra hn; exact h ⟨hp,hq,ha,hn⟩
  linarith [bit_on hb]

lemma choose_edge (hs : PosSet S) (h : R ⊆ S ×ˢ S) (hn : (S.card:ℝ) ≤ k)
    (hk : 0 < k) (hz : 0 < Z) (hb : 0 < b) (hc : 0 < c)
    (g : (2^22)^4 * (c*Z) ≤ b^4)
    (H : inBox 1 (k*Z) (k*Z) R) (hr : (5*b)*k^2 ≤ R.card) :
    ∃ i j, (i,j) ∈ R ∧ b*k < degree R i ∧ b*k < degree (rev R) j ∧
      k*c < co i j ∧ k*c < co j i := by
  by_contra! hn'
  have g1 := light_total h (mul_pos hb hk).le
  have g2 := light_total (rev_sub h) (mul_pos hb hk).le
  have g3 := small_column hs h hn hk hz hb hc g (fun _ _ p => (H _ p).2.2.2)
  have g4 := small_column hs (rev_sub h) hn hk hz hb hc g
    (fun _ _ p => (H _ (mem_rev.mp p)).2.1)
  rw [sum_rev] at g2 g4
  have he : ∑ _e ∈ R, (1:ℝ) ≤ ∑ e ∈ R, (bit (degree R e.1 ≤ b*k) +
      bit (degree (rev R) e.2 ≤ b*k) + bit (co e.1 e.2 ≤ k*c) + bit (co e.2 e.1 ≤ k*c)) := by
    refine sum_le_sum fun ⟨i,j⟩ hij => not_good_bit ?_
    rintro ⟨h1,h2,h3,h4⟩
    exact h4 (hn' i j hij (lt_of_not_ge h1) (lt_of_not_ge h2) (lt_of_not_ge h3))
  simp only [Prod.fst_swap,Prod.snd_swap] at g2 g4
  rw [sum_const,nsmul_eq_mul,mul_one,sum_add_distrib,sum_add_distrib,sum_add_distrib] at he
  have hu := mul_le_mul_of_nonneg_right hn (mul_pos hb hk).le
  linarith only [he,g1,g2,g3,g4,hu,hr,mul_pos hb (sq_pos_of_pos hk)]

end Runner
