import Orbit.Cycling

noncomputable section
open Finset
namespace Runner
open scoped ComplexConjugate

/-- The additive character with numerator z and denominator N. -/
def rootC (N : ℕ) (z : ℤ) := Complex.exp ((z:ℂ)/N*(2*Real.pi*Complex.I))
variable {d m n N : ℕ} {x y : ℤ}

lemma rootC_norm (N : ℕ) (z : ℤ) : ‖rootC N z‖ = 1 := by
  unfold rootC
  convert Complex.norm_exp_ofReal_mul_I ((z:ℝ)/N*(2*Real.pi)) using 3
  push_cast
  ring

lemma rootC_add (N : ℕ) (x y : ℤ) : rootC N (x+y) = rootC N x * rootC N y := by
  simp [rootC,add_div,add_mul,Complex.exp_add]

lemma rootC_neg (N : ℕ) (x : ℤ) : rootC N (-x) = conj (rootC N x) := by
  unfold rootC
  rw [← Complex.exp_conj]
  simp [map_ofNat]
  congr 1
  ring

lemma rootC_one (hN : 0 < N) (x : ℤ) :
    rootC N x = 1 ↔ (N:ℤ) ∣ x := by
  have ht : 2*(Real.pi:ℂ)*Complex.I ≠ 0 := by
    exact mul_ne_zero (by exact_mod_cast (mul_pos (by norm_num) Real.pi_pos).ne') Complex.I_ne_zero
  have hn0 : (N:ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [rootC,Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n,h⟩
    have hn := (div_eq_iff hn0).mp (mul_right_cancel₀ ht h)
    rw [mul_comm] at hn
    exact ⟨n,by exact_mod_cast hn⟩
  rintro ⟨n,rfl⟩
  exact ⟨n,by push_cast;field_simp⟩

lemma rootC_congr (hN : 0 < N) (h : (N:ℤ) ∣ y-x) : rootC N x = rootC N y := by
  have he := (rootC_one hN _).mpr h
  calc
    _ = rootC N x * rootC N (y-x) := by rw [he,mul_one]
    _ = _ := by rw [← rootC_add,add_sub_cancel]

lemma rootC_mod (hN : 0 < N) (h : m ≡ n [MOD N]) (x : ℤ) :
    rootC N (m*x) = rootC N (n*x) := by
  apply rootC_congr hN
  rw [← sub_mul]
  exact dvd_mul_of_dvd_left h.dvd x

lemma rootC_scale (hd : 0 < d) (N : ℕ) (x : ℤ) :
    rootC (N*d) (d*x) = rootC N x := by
  unfold rootC
  push_cast
  congr 2
  by_cases hn : N = 0
  · simp [hn]
  have hd0 : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hn0 : (N:ℂ) ≠ 0 := by exact_mod_cast hn
  field_simp

lemma rootC_primitive (hN : 0 < N) (n : ℕ) (x : ℤ) :
    rootC N (n*x) = rootC (red N n) (red n N*x) := by
  have hg := Nat.gcd_pos_of_pos_left n hN
  have he := rootC_scale hg (red N n) (red n N*x)
  rw [red_mul,← mul_assoc,mul_comm (↑(N.gcd n):ℤ),← Nat.cast_mul,red_mul'] at he
  exact he

lemma rootC_total (hN : 0 < N) (x : ℤ) :
    ∑ i ∈ range N, rootC N (i*x) = if (N:ℤ) ∣ x then (N:ℂ) else 0 := by
  have h (i : ℕ) : rootC N (i*x) = (rootC N x)^i := by
    unfold rootC
    rw [← Complex.exp_nat_mul]
    push_cast
    congr 1
    ring
  simp_rw [h]
  split
  next hd => simp [(rootC_one hN _).mpr hd]
  next hd =>
    rw [geom_sum_eq (mt (rootC_one hN _).mp hd),← h,
      (rootC_one hN _).mpr (dvd_mul_right ..),sub_self,zero_div]

end Runner
