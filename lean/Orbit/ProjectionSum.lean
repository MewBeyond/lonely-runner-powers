import Orbit.ProjectionIndex

noncomputable section
open Finset
namespace Runner
def surcharge (γ : ℝ) (b : ℕ) := ∑ t ∈ b.divisors, (t:ℝ)^(-γ)
def delay (b : ℕ) := surcharge (4/5) b
def attenuation (d b : ℕ) := ((d.gcd b : ℕ):ℝ)^(-(9/10):ℝ)

variable {v w N d a b i : ℕ}

lemma surcharge_nn (γ : ℝ) (b : ℕ) : 0 ≤ surcharge γ b :=
  sum_nonneg fun _ _ => by positivity
lemma delay_one (hb : 0 < b) : 1 ≤ delay b := by
  have h := single_le_sum (f:=fun t : ℕ => (t:ℝ)^(-(4/5):ℝ)) (fun _ _ => by positivity)
    (Nat.one_mem_divisors.mpr hb.ne')
  simpa only [Nat.cast_one,Real.one_rpow] using h

lemma attenuate (hc : a.Coprime b) (hd : 0 < d) :
    (d:ℝ)^(-(9/10):ℝ) ≤ attenuation d b * attenuation d a := by
  have h := ((hc.symm.of_dvd_left (Nat.gcd_dvd_right d b)).of_dvd_right
    (Nat.gcd_dvd_right d a)).mul_dvd_of_dvd_of_dvd
    (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_left ..)
  have hp := Nat.gcd_pos_of_pos_left b hd
  have hq := Nat.gcd_pos_of_pos_left a hd
  unfold attenuation
  rw [← Real.mul_rpow (by positivity) (by positivity)]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast Nat.le_of_dvd hd h)
    (by norm_num)

lemma projection_delay (hv : 0 < v) (hb : 0 < b) (u : ℕ) :
    ∑ i ∈ (range (v*b)).filter (fun i => i%v=u), (attenuation (red (v*b) i) b)^2 ≤
      delay b := by
  have hm : ∀ i ∈ (range (v*b)).filter (fun i => i%v=u),
      (red (v*b) i).gcd b ∈ b.divisors := fun _ _ =>
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right ..,hb.ne'⟩
  rw [← sum_fiberwise_of_maps_to hm]
  unfold delay surcharge
  refine sum_le_sum fun t ht => ?_
  have he := (Nat.mem_divisors.mp ht).1
  have h0 : (0:ℝ) < t := by exact_mod_cast Nat.pos_of_dvd_of_pos he hb
  rw [filter_filter]
  let F := (range (v*b)).filter (fun i => i%v=u ∧ (red (v*b) i).gcd b=t)
  calc
    _ = ∑ _i ∈ F, ((t:ℝ)^(-(9/10):ℝ))^2 :=
      sum_congr rfl fun i hi => by unfold attenuation;rw [(mem_filter.mp hi).2.2]
    _ = F.card*((t:ℝ)^(-(9/10):ℝ))^2 := by rw [sum_const,nsmul_eq_mul]
    _ ≤ (t:ℝ)*((t:ℝ)^(-(9/10):ℝ))^2 :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (projection_size hv hb he u)) (sq_nonneg _)
    _ = _ := by
      rw [mul_comm,← Real.rpow_mul_natCast h0.le,← Real.rpow_add_one h0.ne']
      norm_num

lemma lift_energy {f : ℕ → ℂ} (hv : 0 < v) (hb : 0 < b) (he : v*b = N)
    (h : ∀ i j, i ≡ j [MOD v] → f i = f j) (hs : ∑ i ∈ range v, ‖f i‖^2 ≤ 1) :
    ∑ i ∈ range N, (‖f i‖*attenuation (red N i) b)^2 ≤ delay b := by
  subst N
  have hm : ∀ i ∈ range (v*b), i%v ∈ range v := fun _ _ => mem_range.mpr (Nat.mod_lt _ hv)
  rw [← sum_fiberwise_of_maps_to hm]
  have h0 := surcharge_nn (4/5) b
  refine le_trans (b:=∑ u ∈ range v, ‖f u‖^2 * delay b) ?_ ?_
  · refine sum_le_sum fun u _ => ?_
    apply le_trans _ (mul_le_mul_of_nonneg_left (projection_delay hv hb u) (sq_nonneg _))
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    have g : i ≡ u [MOD v] := (Nat.mod_modEq i v).symm.trans (by rw [(mem_filter.mp hi).2])
    rw [h i u g,mul_pow]
  rw [← sum_mul]
  exact mul_le_of_le_one_left h0 hs

end Runner
