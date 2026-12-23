import Orbit.EndPoint

noncomputable section
open Finset
namespace Runner

variable {S T : Finset ℕ} {E R : Links} {f g : ℕ} {x y : ℕ → ℝ}
    {n A D : ℝ}

def weighted (E : Links) := ∑ e ∈ E, edgeWt true e

lemma all_edges (E : Links) : ∑ e ∈ E, edgeWt false e = (E.card:ℝ) := by
  simp [edgeWt]

lemma Extracted.kept_four {thin : Bool} (H : Extracted thin E S T R f g x y)
    (hn : (S.card:ℝ) ≤ n) (hn' : (T.card:ℝ) ≤ n) :
    (72/100 * ∑ e ∈ E, edgeWt thin e)^4 ≤ n^6 * (factor thin)^4 *
      (gain (thickness f g)^4 * edgeNorm R x y ^4) := by
  have u : 0 ≤ ∑ e ∈ E, edgeWt thin e := by
    apply sum_nonneg
    intro i _
    unfold edgeWt
    split
    · exact mul_nonneg (mask_range _).1 (mask_range _).1
    exact zero_le_one
  have h := pow_le_pow_left₀ (mul_nonneg (by norm_num) u) H.kept 4
  simp only [mul_pow, wt_four (Nat.cast_nonneg _)] at h
  rw [mul_pow]
  refine h.trans ?_
  have n0 : 0 ≤ n := (Nat.cast_nonneg _).trans hn
  have a := mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg S.card) hn 3)
    (pow_le_pow_left₀ (Nat.cast_nonneg T.card) hn' 3) (by positivity) (by positivity)
  have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right a
    (show 0 ≤ factor thin ^ 4 by positivity))
    (show 0 ≤ gain (thickness f g)^4 * edgeNorm R x y ^4 by positivity)
  linarith only [h1]

lemma Extracted.plain (H : Extracted false E S T R f g x y)
    (hn : (S.card:ℝ) ≤ n) (hn' : (T.card:ℝ) ≤ n) :
    (72/100 * E.card)^4 ≤ n^6 * (2^20)^4 *
      (gain (thickness f g)^4 * edgeNorm R x y ^4) := by
  simpa only [all_edges,factor, Bool.false_eq_true,if_false] using H.kept_four hn hn'

lemma Extracted.rect_ineq (H : Extracted false E S T R f g x y)
    (hs : PosSet S) (ht : PosSet T) (h : E ⊆ S ×ˢ T)
    (hn : (S.card:ℝ) ≤ n) (hn' : (T.card:ℝ) ≤ n)
    (ha : 0 ≤ A) (hd : 0 ≤ D) (b : inBox 1 A D E) :
    (E.card:ℝ)^4 * ninth (thickness f g) ≤ (2^22)^4 * n^6 * (A*D) := by
  have a := co_pos H.fp g
  have d := co_pos H.gp f
  have z := thickness_pos H.fp H.gp
  have r := (H.to_rect H.sub b).norm_full (H.sub.trans h) hs ht H.fp H.gp
    H.xl H.yr (by positivity) (by positivity)
  rw [div_mul_div_comm,← thickness_eq, ← mul_div_assoc, le_div_iff₀ z] at r
  have t := mul_le_mul_of_nonneg_right (H.plain hn hn') (ninth_nn z.le)
  rw [mul_assoc, mul_assoc (gain _ ^ 4), mul_left_comm (gain _ ^ 4),gain_cancel z.le] at t
  have m := mul_le_mul_of_nonneg_left r (show 0 ≤ n^6 * (2^20)^4 by positivity)
  have n0 : 0 ≤ n := (Nat.cast_nonneg _).trans hn
  linarith only [t,m,show 0 ≤ n^6*(A*D) by positivity]

lemma rect_bound (hs : PosSet S) (ht : PosSet T) (h : E ⊆ S ×ˢ T)
    (hn : (S.card:ℝ) ≤ n) (hn' : (T.card:ℝ) ≤ n)
    (ha : 0 ≤ A) (hd : 0 ≤ D) (b : inBox 1 A D E) :
    (E.card:ℝ)^4 ≤ (2^22)^4 * n^6 * (A*D) := by
  rcases E.eq_empty_or_nonempty with eq|he
  · subst E; simp only [card_empty,Nat.cast_zero,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true]
    positivity
  obtain ⟨R,f,g,x,y,H⟩ := extract h hs ht (thin:=false)
    (by rw [all_edges]; exact_mod_cast card_pos.mpr he)
  exact (le_mul_of_one_le_right (by positivity) (ninth_one (thickness_ge H.fp H.gp))).trans
    (H.rect_ineq hs ht h hn hn' ha hd b)

end Runner
