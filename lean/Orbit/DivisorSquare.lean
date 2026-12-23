import Orbit.ScalePair

noncomputable section
open Finset
namespace Runner
variable {n i j : ℕ} {γ : ℝ}

lemma join_dvd (hn : 0 < n) :
    ∀ p ∈ n.divisors ×ˢ n.divisors, p.1.lcm p.2 ∈ n.divisors := by
  rintro ⟨u,v⟩ h
  obtain ⟨a,b⟩ := mem_product.mp h
  exact Nat.mem_divisors.mpr ⟨Nat.lcm_dvd (Nat.mem_divisors.mp a).1 (Nat.mem_divisors.mp b).1,
    hn.ne'⟩

lemma join_count (n j : ℕ) :
    ((((n.divisors ×ˢ n.divisors).filter (fun p => p.1.lcm p.2 = j)).card):ℝ) ≤ tauDiv j ^ 2 := by
  by_cases hj : j = 0
  · subst j
    have h : (n.divisors ×ˢ n.divisors).filter (fun p => p.1.lcm p.2 = 0) = ∅ := by
      refine eq_empty_of_forall_notMem ?_
      rintro ⟨x,y⟩ g
      obtain ⟨q,e⟩ := mem_filter.mp g
      obtain ⟨a,b⟩ := mem_product.mp q
      exact (Nat.lcm_pos (Nat.pos_of_mem_divisors a) (Nat.pos_of_mem_divisors b)).ne' e
    rw [h,card_empty,Nat.cast_zero]
    positivity
  have e : tauDiv j ^ 2 = (((j.divisors ×ˢ j.divisors).card):ℝ) := by
    rw [card_product,tauDiv,Nat.cast_mul,pow_two]
  rw [e]
  apply Nat.cast_le.mpr
  refine card_le_card ?_
  rintro ⟨x,y⟩ h
  have he : x.lcm y = j := (mem_filter.mp h).2
  exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨he ▸ Nat.dvd_lcm_left x y,hj⟩,
    Nat.mem_divisors.mpr ⟨he ▸ Nat.dvd_lcm_right x y,hj⟩⟩

lemma join_cost (n : ℕ) (hj : 0 < j) (hγ : 0 ≤ γ) :
    (∑ p ∈ (n.divisors ×ˢ n.divisors).filter (fun p => p.1.lcm p.2 = j),
      (p.1:ℝ)^(-γ)*(p.2:ℝ)^(-γ)) ≤ divBudget*(j:ℝ)^(-(γ-1/200)) := by
  let E := (n.divisors ×ˢ n.divisors).filter (fun p => p.1.lcm p.2 = j)
  refine le_trans (b:=∑ _p ∈ E, (j:ℝ)^(-γ)) (sum_le_sum fun p hp => ?_) ?_
  · obtain ⟨h,e⟩ := mem_filter.mp hp
    obtain ⟨a,b⟩ := mem_product.mp h
    have hg := Nat.lcm_dvd_mul p.1 p.2
    rw [e] at hg
    have ht := Nat.le_of_dvd (mul_pos (Nat.pos_of_mem_divisors a) (Nat.pos_of_mem_divisors b)) hg
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast ht) (neg_nonpos.mpr hγ)
  rw [sum_const,nsmul_eq_mul]
  apply le_trans (mul_le_mul_of_nonneg_right ((join_count n j).trans (tau_square hj))
    (by positivity))
  rw [mul_assoc,← Real.rpow_add (by positivity : 0 < (j:ℝ)),
    show 1/200 + -γ = -(γ-1/200) by ring]

lemma surcharge_square (hn : 0 < n) (h : 0 ≤ γ) :
    surcharge γ n ^ 2 ≤ divBudget*surcharge (γ-1/200) n := by
  unfold surcharge
  rw [pow_two,sum_mul_sum,← sum_product' _ _ (fun u v : ℕ => (u:ℝ)^(-γ)*(v:ℝ)^(-γ)),
    ← sum_fiberwise_of_maps_to (join_dvd hn),mul_sum]
  exact sum_le_sum fun j g => join_cost n (Nat.pos_of_mem_divisors g) h

lemma delay_eighth (hn : 0 < n) :
    delay n ^ 8 ≤ divBudget^7 * surcharge (157/200) n := by
  have hu (γ : ℝ) (h : 0 ≤ γ) (a : ℝ) (ha : 0 ≤ a) (b : ℝ) (hb : 0 ≤ b)
      (e : a ≤ b*surcharge γ n) :
      a^2 ≤ b^2*divBudget*surcharge (γ-1/200) n := by
    apply le_trans (pow_le_pow_left₀ ha e 2)
    rw [mul_pow,mul_assoc]
    exact mul_le_mul_of_nonneg_left (surcharge_square hn h) (sq_nonneg _)
  have d0 := divBudget_pos
  have h1 := surcharge_square hn (show (0:ℝ) ≤ 4/5 by norm_num)
  have h2 := hu _ (by norm_num) _ (by positivity) _ d0.le h1
  have h3 := hu _ (by norm_num) _ (by positivity) _ (by positivity) h2
  unfold delay
  rw [show (4:ℝ)/5-1/200-1/200-1/200=157/200 by norm_num] at h3
  linarith only [h3]

end Runner
