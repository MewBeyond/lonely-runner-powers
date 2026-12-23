import Orbit.PairLabels

noncomputable section
open Finset
namespace Runner
open scoped ComplexConjugate
variable {v w i j : ℕ} {f g : ℕ → ℝ}

/-- Rescaling to the common denominator preserves the phases. -/
lemma coupling_char (hv : 0 < v) (hw : 0 < w) (i n m : ℕ) (z : ℤ) :
    rootC v ↑(n*i) * conj (rootC w ↑(m*i)) * rootC (pitch v w) (i*z) =
      rootC (pitch v w) ((i:ℤ)*(z + ↑(red w v*n) - ↑(red v w*m))) := by
  have h1 := rootC_scale (red_pos hw v) v ↑(n*i)
  have h2 := rootC_scale (red_pos hv w) w ↑(m*i)
  change rootC (pitch w v) _ = _ at h2
  rw [pitch_swap] at h2
  rw [← h1,← h2,← rootC_neg]
  unfold pitch
  rw [← rootC_add,← rootC_add]
  push_cast
  congr 1
  ring

lemma coupled_orth (hv : 0 < v) (hw : 0 < w) (n m : ℕ) (z : ℤ) :
    ∑ i ∈ range (pitch v w),
      (rootC v ↑(n*i) * conj (rootC w ↑(m*i)) * rootC (pitch v w) (i*z)) =
        (bit (aligned v w n m z):ℂ) * pitch v w := by
  simp_rw [coupling_char hv hw]
  rw [rootC_total (pitch_pos hv hw)]
  split
  next h => rw [bit_on (show aligned v w n m z from h),Complex.ofReal_one,one_mul]
  next h => rw [bit_off (show ¬aligned v w n m z from h),Complex.ofReal_zero,zero_mul]

lemma coupled_terms (v w : ℕ) (f g : ℕ → ℝ) (i : ℕ) (z : ℤ) :
    charAvg v f i * conj (charAvg w g i) * rootC (pitch v w) (i*z) =
    (∑ n ∈ range v, ∑ m ∈ range w, ((f n:ℂ)*g m) *
      (rootC v ↑(n*i) * conj (rootC w ↑(m*i)) * rootC (pitch v w) (i*z))) / (v*w:ℂ) := by
  simp only [charAvg,map_div₀,map_natCast,map_sum,map_mul,Complex.conj_ofReal,div_mul_div_comm,
      sum_mul_sum]
  rw [div_mul_eq_mul_div]
  simp only [sum_mul]
  congr 1
  exact sum_congr rfl fun n _ => sum_congr rfl fun m _ => by ring

theorem pairRate_inversion (hv : 0 < v) (hw : 0 < w) (f g : ℕ → ℝ) (z : ℤ) :
    (pairRate v w f g z : ℂ) =
      ∑ i ∈ range (pitch v w),
        charAvg v f i * conj (charAvg w g i) * rootC (pitch v w) (i*z) := by
  have hp : (pitch v w:ℂ) ≠ 0 := by exact_mod_cast (pitch_pos hv hw).ne'
  simp_rw [coupled_terms]
  rw [← sum_div,rotateSum]
  simp_rw [← mul_sum,coupled_orth hv hw]
  have he : (v:ℂ)*w = (pitch v w:ℂ)*↑(v.gcd w) := by exact_mod_cast product_pitch v w
  simp only [pairRate,Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_mul,
    Complex.ofReal_natCast,he]
  simp_rw [← mul_assoc,← sum_mul]
  field_simp

def residualRate (v w : ℕ) (f g : ℕ → ℝ) (z : ℤ) :=
  pairRate v w f g z - labelMean v f * labelMean w g

lemma prefix_formula (hv : 0 < v) (hw : 0 < w) (f g : ℕ → ℝ) (Z : ℕ) :
    ((∑ z ∈ Icc 1 Z, residualRate v w f g z:ℝ):ℂ) =
      ∑ i ∈ (range (pitch v w)).erase 0,
        charAvg v f i * conj (charAvg w g i) * waves (pitch v w) i Z := by
  have e (z : ℕ) : (residualRate v w f g z:ℂ) =
      ∑ i ∈ (range (pitch v w)).erase 0,
        charAvg v f i * conj (charAvg w g i) * rootC (pitch v w) (i*(z:ℤ)) := by
    rw [residualRate,Complex.ofReal_sub,Complex.ofReal_mul,pairRate_inversion hv hw,
      sum_erase_eq_sub (mem_range.mpr (pitch_pos hv hw))]
    simp only [charAvg_zero,Complex.conj_ofReal,Nat.cast_zero,zero_mul,rootC,
      Int.cast_zero,zero_div,Complex.exp_zero,mul_one]
  rw [Complex.ofReal_sum]
  simp_rw [e]
  rw [sum_comm]
  simp only [waves,mul_sum,Nat.cast_mul]

theorem label_discrepancy {D Z : ℕ} {W : ℝ} (hD : 0 < D) (hv : 0 < v) (hw : 0 < w)
    (F : Labels D v f) (G : Labels D w g) (hW : 0 < W) (hZ : (Z:ℝ) ≤ W) :
    |∑ z ∈ Icc 1 Z, residualRate v w f g z| ≤ scaleDiff D W (red v w) (red w v) := by
  rw [← Real.norm_eq_abs,← Complex.norm_real,prefix_formula hv hw]
  exact mixed_waves hD hv hw (red_pos hv _) (red_pos hw _) rfl (pitch_swap v w)
    (red_cop hv w) (charAvg_stable hv F.toStable) (charAvg_stable hw G.toStable)
    (F.parseval hv) (G.parseval hw) hW hZ

end Runner
