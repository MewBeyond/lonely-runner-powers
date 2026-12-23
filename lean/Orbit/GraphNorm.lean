import Orbit.WideRow

noncomputable section
open Finset
namespace Runner

variable {R : Links} {S T : Finset ℕ} {x y : ℕ → ℝ} {i j f g : ℕ} {e A D : ℝ}

lemma rect.norm_full (H : rect e A D R f g) (h : R ⊆ S ×ˢ T)
    (hs : PosSet S) (ht : PosSet T) (hf : 0 < f) (hg : 0 < g)
    (hx : x ∈ simplex S) (hy : y ∈ simplex T) (ha : 0 ≤ A) (hd : 0 ≤ D) :
    edgeNorm R x y ^ 4 ≤ 16 * (A*D) := by
  have hr := grid_schur h hx hy (fun i hi => H.wide_row (hs i hi) hf hg h ht ha hd)
    (fun j hj => H.flip.wide_row (ht j hj) hg hf (rev_sub h) hs hd ha |>.trans_eq
      (by rw [mul_comm D])) (by
      intro i j he
      obtain ⟨hi,hj⟩ := mem_product.mp (h he)
      have u := pressure_pos (hs _ hi) hf
      have v := pressure_pos (ht _ hj) hg
      exact ⟨by positivity,by positivity,by rw [div_mul_div_comm,mul_comm (pressure g j),
        div_self (by positivity)]⟩)
  have h1 := pow_le_pow_left₀ (sq_nonneg _) hr 2
  rw [← pow_mul,mul_pow,Real.sq_sqrt (mul_nonneg ha hd)] at h1
  norm_num at h1
  exact h1

lemma degree_factor {a b : ℝ} (h : 0 ≤ e) (hu : e < 1) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hx : 0 ≤ A) (hl : (1-e)*A ≤ a*b) :
    (1+e*A/a)*(1+e*A/b) ≤ (1+e*A)/(1-e) := by
  have an : 0 < a := by linarith
  have bn : 0 < b := by linarith
  have hi : 0 < 1-e := by linarith
  calc
    _ ≤ (1+e*A)*(1+e*A/(a*b)) := by
      field_simp
      linarith only [mul_nonneg (mul_nonneg h hx)
        (mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb))]
    _ ≤ (1+e*A)/(1-e) := by
      rw [div_eq_mul_inv (1+e*A)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [← one_div]
      field_simp
      linarith only [mul_le_mul_of_nonneg_left hl h]

lemma rect.degree_prod (H : rect e A D R f g) (hij : (i,j) ∈ R)
    (hi : 0 < i) (hj : 0 < j) (hf : 0 < f) (hg : 0 < g)
    (he : 0 ≤ e) (he' : e < 1) (ha : 0 ≤ A) (hd : 0 ≤ D) :
    degree R i * degree (rev R) j ≤
      ((1+e*A)/(1-e))*((1+e*D)/(1-e)) := by
  have a := H.degree_le hi hf hg he ha hd
  have b := H.flip.degree_le (i:=j) hj hg hf he hd ha
  have hij' : (j,i) ∈ rev R := mem_rev.mpr hij
  obtain ⟨h1,_,h2,_⟩ := H i j hij
  have c := degree_factor he he' (co_ge hi f) (co_ge hg j) ha h1
  have d := degree_factor he he' (co_ge hf i) (co_ge hj g) hd h2
  refine (mul_le_mul a b (deg_pos hij').le ((deg_pos hij).le.trans a)).trans ?_
  have u := co_pos hf i
  have v := co_pos hj g
  have w : 0 < 1-e := by linarith
  refine le_trans (le_of_eq ?_) (mul_le_mul c d (by positivity) (by positivity))
  ring

lemma row_inv (R : Links) (i : ℕ) {L : ℝ} (hL : 0 ≤ L) :
    (∑ _j ∈ hood R i, L / degree R i) ≤ L := by
  rw [sum_const, nsmul_eq_mul]
  change degree R i * _ ≤ _
  rcases (show 0 ≤ degree R i from Nat.cast_nonneg _).eq_or_lt with a|a
  · rw [← a,zero_mul]
    exact hL
  rw [mul_div_cancel₀ _ a.ne']

end Runner
