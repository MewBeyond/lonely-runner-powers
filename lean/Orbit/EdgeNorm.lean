import Orbit.EdgeBasics

noncomputable section
open Finset
namespace Runner

variable {R E : Links} {S T : Finset ℕ} {x y : ℕ → ℝ} {i j f g : ℕ}

lemma rect_prod_total (h : R ⊆ S ×ˢ T) (hx : x ∈ simplex S) (hy : y ∈ simplex T) :
    ∑ e ∈ R, x e.1 * y e.2 ≤ 1 := by
  refine (sum_le_sum_of_subset_of_nonneg h (f:=fun e => x e.1 * y e.2)
    (fun _ _ _ => mul_nonneg (prob_nn hx _) (prob_nn hy _))).trans_eq ?_
  rw [sum_product]
  simp only [← mul_sum,prob_sum hy,mul_one,prob_sum hx]

lemma norm_nn (R : Links) (hx : x ∈ simplex S) (hy : y ∈ simplex T) :
    0 ≤ edgeNorm R x y :=
  sum_nonneg fun _ _ => mul_nonneg (wt_nonneg (prob_nn hx _)) (wt_nonneg (prob_nn hy _))

lemma norm_four (h : R ⊆ S ×ˢ T) (hx : x ∈ simplex S) (hy : y ∈ simplex T) :
    edgeNorm R x y ^ 4 ≤ R.card := by
  have hn : ∀ e ∈ R, 0 ≤ x e.1 * y e.2 :=
    fun e _ => mul_nonneg (prob_nn hx _) (prob_nn hy _)
  have ht := wt_schwarz hn (y:=fun _ => (1:ℝ)) (fun _ _ => zero_le_one)
  have e : edgeNorm R x y = ∑ e ∈ R, wt (x e.1 * y e.2) :=
    sum_congr rfl fun i _ => (wt_mul (prob_nn hx i.1) (prob_nn hy i.2)).symm
  rw [e]
  simp only [mul_one,one_pow,sum_const,nsmul_eq_mul] at ht
  exact ht.trans (mul_le_of_le_one_left (Nat.cast_nonneg _)
    (pow_le_one₀ (sum_nonneg hn) (rect_prod_total h hx hy)))

lemma norm_half (h : R ⊆ S ×ˢ T) (hx : x ∈ simplex S) (hy : y ∈ simplex T) :
    edgeNorm R x y ^ 2 ≤ ∑ e ∈ R, rad4 (x e.1 * y e.2) ^ 2 := by
  let a := fun e : ℕ × ℕ => rad4 (x e.1 * y e.2)
  have e : edgeNorm R x y = ∑ e ∈ R, (a e)^2 * a e := by
    refine sum_congr rfl fun i _ => ?_
    rw [← wt_mul (prob_nn hx _) (prob_nn hy _),
      wt_root (mul_nonneg (prob_nn hx _) (prob_nn hy _))]
    unfold a rad4
    ring
  rw [e]
  refine (sum_mul_sq_le_sq_mul_sq R (fun e => a e ^ 2) a).trans ?_
  apply mul_le_of_le_one_left (sum_nonneg fun _ _ => sq_nonneg _)
  refine le_trans (le_of_eq ?_) (rect_prod_total h hx hy)
  apply sum_congr rfl
  intro i _
  rw [← pow_mul]
  exact rad4_four (mul_nonneg (prob_nn hx _) (prob_nn hy _))

lemma schur_pair {x y a b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 1 ≤ a*b) :
    2 * rad4 (x*y)^2 ≤ x*a + y*b := by
  have h : x*y ≤ x*a*(y*b) := by
    linarith only [le_mul_of_one_le_right (mul_nonneg hx hy) hc]
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity)
  rw [mul_pow,← pow_mul]
  norm_num only [show 2*2=4 by decide,rad4_four (mul_nonneg hx hy)]
  linarith only [sq_nonneg (x*a-y*b),h]

lemma grid_schur (h : R ⊆ S ×ˢ T) (hx : x ∈ simplex S) (hy : y ∈ simplex T)
    {a b : ℕ → ℕ → ℝ} {L : ℝ} (hr : ∀ i ∈ S, ∑ j ∈ hood R i, a i j ≤ L)
    (hc : ∀ j ∈ T, ∑ i ∈ hood (rev R) j, b j i ≤ L)
    (he : ∀ i j, (i,j) ∈ R → 0 ≤ a i j ∧ 0 ≤ b j i ∧ 1 ≤ a i j * b j i) :
    edgeNorm R x y ^ 2 ≤ L := by
  have l := row_sum_bound h hx hr
  have r := row_sum_bound (rev_sub h) hy hc
  rw [sum_rev] at r
  simp only [Prod.fst_swap,Prod.snd_swap] at r
  have q : 2 * (∑ e ∈ R, rad4 (x e.1 * y e.2) ^ 2) ≤ L+L := by
    rw [mul_sum]
    refine le_trans ?_ (add_le_add l r)
    rw [← sum_add_distrib]
    apply sum_le_sum
    rintro ⟨i,j⟩ hi
    obtain ⟨hi,hj,hij⟩ := he i j hi
    exact schur_pair (prob_nn hx i) (prob_nn hy j) hi hj hij
  linarith only [q,norm_half h hx hy]

end Runner
