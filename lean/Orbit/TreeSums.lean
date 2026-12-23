import Orbit.FactorTree

noncomputable section
open Finset
namespace Runner
namespace Trio

variable {n a b T : ℕ}

lemma reciprocal_sum (n : ℕ) : ∑ a ∈ Icc 1 n, (1:ℝ)/a ≤ 1+Real.log n := by
  simpa [harmonic_eq_sum_Icc,one_div] using harmonic_le_one_add_log n

lemma sum_by_product (T : ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ n ∈ Icc 1 T, ∑ a ∈ n.divisors, f a (n/a)) =
      ∑ a ∈ Icc 1 T, ∑ b ∈ Icc 1 (T/a), f a b := by
  let s := (Icc 1 T).sigma Nat.divisors
  let t := (Icc 1 T).sigma (fun a => Icc 1 (T/a))
  let g := fun p : Σ _ : ℕ, ℕ => f p.2 (p.1/p.2)
  let h := fun p : Σ _ : ℕ, ℕ => f p.1 p.2
  let i := fun p : Σ _ : ℕ, ℕ => (⟨p.2,p.1/p.2⟩ : Σ _ : ℕ, ℕ)
  let j := fun p : Σ _ : ℕ, ℕ => (⟨p.1*p.2,p.1⟩ : Σ _ : ℕ, ℕ)
  have hj (p) (hp : p ∈ t) : 0 < p.1 ∧ 0 < p.2 ∧ p.1 * p.2 ≤ T := by
    obtain ⟨a,b⟩ := mem_sigma.mp hp
    have ha : 0 < p.1 := (mem_Icc.mp a).1
    exact ⟨ha,(mem_Icc.mp b).1, by
      rw [mul_comm];exact (Nat.le_div_iff_mul_le ha).mp (mem_Icc.mp b).2⟩
  have he : ∑ p ∈ s, g p = ∑ p ∈ t, h p := by
    apply sum_bij' (fun p _ => i p) (fun p _ => j p)
    · rintro ⟨n,a⟩ hp
      obtain ⟨hn,ha⟩ := mem_sigma.mp hp
      have hh : n ≤ T := (mem_Icc.mp hn).2
      have hd := Nat.mem_divisors.mp ha
      exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors ha,
        (Nat.le_of_dvd (Nat.pos_of_ne_zero hd.2) hd.1).trans hh⟩,
        mem_Icc.mpr ⟨quotient_pos ha,Nat.div_le_div_right hh⟩⟩
    · intro p hp
      obtain ⟨h1,h2,h3⟩ := hj p hp
      exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨mul_pos h1 h2,h3⟩,
        Nat.mem_divisors.mpr ⟨dvd_mul_right ..,(mul_pos h1 h2).ne'⟩⟩
    · rintro ⟨n,a⟩ hp
      have hd : a ∣ n := (Nat.mem_divisors.mp (mem_sigma.mp hp).2).1
      simp only [i,j,Nat.mul_div_cancel' hd]
    · rintro ⟨a,b⟩ hp
      have ha : 0 < a := (hj _ hp).1
      simp only [i,j,Nat.mul_div_cancel_left _ ha]
    exact fun _ _ => rfl
  exact (sum_sigma _ _ g).symm.trans (he.trans (sum_sigma _ _ h))

lemma reciprocal_trees (d T : ℕ) :
    ∑ a ∈ Icc 1 T, trees d a / a ≤ (1+Real.log T:ℝ)^(2^d:ℕ) := by
  induction d with
  | zero => simpa only [trees_zero,pow_zero,pow_one] using reciprocal_sum T
  | succ d ih =>
    rw [pow_succ,pow_mul]
    refine le_trans (b:=(∑ a ∈ Icc 1 T, trees d a / a)^2) ?_
      (pow_le_pow_left₀ (sum_nonneg fun _ _ => div_nonneg (trees_nn ..) (by positivity)) ih _)
    have h (n : ℕ) :
        trees (d+1) n / n = ∑ a ∈ n.divisors, (trees d a / a)*(trees d (n/a)/(n/a:ℕ)) := by
      rw [trees_succ,sum_div]
      refine sum_congr rfl fun a ha => ?_
      rw [div_mul_div_comm,← Nat.cast_mul,Nat.mul_div_cancel' (Nat.mem_divisors.mp ha).1]
    simp_rw [h]
    rw [sum_by_product T (fun a b => (trees d a/a)*(trees d b/b)),sq,sum_mul_sum]
    refine sum_le_sum fun a _ => sum_le_sum_of_subset_of_nonneg ?_ ?_
    · exact fun _ he => mem_Icc.mpr ⟨(mem_Icc.mp he).1,
        (mem_Icc.mp he).2.trans (Nat.div_le_self ..)⟩
    exact fun _ _ _ => mul_nonneg (div_nonneg (trees_nn ..) (by positivity))
      (div_nonneg (trees_nn ..) (by positivity))

lemma log_width (n : ℕ) : 1 ≤ (1+Real.log n:ℝ) := by
  rcases Nat.eq_zero_or_pos n with h|h
  · simp [h]
  exact le_add_of_nonneg_right (Real.log_nonneg (by exact_mod_cast h))

lemma div_floor_cast (T : ℕ) (ha : 0<a) : ((T/a:ℕ):ℝ) ≤ T/a := by
  rw [le_div_iff₀ (Nat.cast_pos.mpr ha)]
  exact_mod_cast Nat.div_mul_le_self T a

lemma total_trees (d T : ℕ) :
    ∑ a ∈ Icc 1 T, trees d a ≤ T*(1+Real.log T:ℝ)^((2^d:ℕ)-1) := by
  induction d generalizing T with
  | zero => simp [trees_zero,Nat.card_Icc]
  | succ d ih =>
    let W := (1+Real.log T:ℝ)
    let m := (2^d:ℕ)-1
    have hp : 0 ≤ W := zero_le_one.trans (log_width T)
    have he : (2^(d+1):ℕ)-1 = 2^d+m := by
      have hg := pow_pos (show 0 < (2:ℕ) by decide) d
      rw [pow_succ];unfold m;omega
    have h (a : ℕ) (ha : a ∈ Icc 1 T) :
        (∑ b ∈ Icc 1 (T/a), trees d a*trees d b) ≤ (T*W^m)*(trees d a/a) := by
      obtain ⟨g,u⟩ := mem_Icc.mp ha
      have hl : 0 < T/a := Nat.div_pos u g
      have ht : 1+Real.log (T/a:ℕ) ≤ W :=
        add_le_add_left (Real.log_le_log (Nat.cast_pos.mpr hl)
          (Nat.cast_le.mpr (Nat.div_le_self ..))) _
      rw [← mul_sum]
      refine (mul_le_mul_of_nonneg_left (ih _) (trees_nn d a)).trans ?_
      exact (mul_le_mul_of_nonneg_left
        (mul_le_mul (div_floor_cast T g) (pow_le_pow_left₀
          (zero_le_one.trans (log_width _)) ht m)
          (pow_nonneg (zero_le_one.trans (log_width _)) m) (by positivity))
        (trees_nn d a)).trans_eq (by ring)
    simp only [trees_succ]
    rw [sum_by_product T (fun a b => trees d a*trees d b),he,pow_add]
    refine (sum_le_sum h).trans ?_
    rw [← mul_sum]
    exact (mul_le_mul_of_nonneg_left (reciprocal_trees d T)
      (show 0 ≤ (T:ℝ)*W^m by positivity)).trans_eq (by unfold W;ring)

end Trio
end Runner
