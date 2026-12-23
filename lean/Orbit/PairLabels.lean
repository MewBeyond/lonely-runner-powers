import Orbit.LabelTransform
import Orbit.Labels

noncomputable section
open Finset
namespace Runner

/-- Difference in the order second center minus first, measured in
units of the reciprocal common period. -/
def aligned (v w n m : ℕ) (z : ℤ) :=
  (pitch v w:ℤ) ∣ z + ↑(red w v*n) - ↑(red v w*m)

instance (v w n m : ℕ) (z : ℤ) : Decidable (aligned v w n m z) := by
  unfold aligned;infer_instance

def pairRate (v w : ℕ) (f g : ℕ → ℝ) (z : ℤ) :=
  (∑ n ∈ range v, ∑ m ∈ range w, (f n * g m) * bit (aligned v w n m z)) /
    ((v.gcd w:ℕ):ℝ)

variable {D v w n m i : ℕ} {f g : ℕ → ℝ} {z : ℤ}

lemma product_pitch (v w : ℕ) : v*w = pitch v w * v.gcd w := by
  rw [pitch,mul_assoc,red_mul']

lemma aligned_swap (v w n m : ℕ) (z : ℤ) :
    aligned v w n m (-z) ↔ aligned w v m n z := by
  unfold aligned
  rw [pitch_swap w v,show -z + ↑(red w v*n) - ↑(red v w*m) =
    -(z+↑(red v w*m)-↑(red w v*n)) by ring,dvd_neg]

lemma pairRate_swap (v w : ℕ) (f g : ℕ → ℝ) (z : ℤ) :
    pairRate v w f g (-z) = pairRate w v g f z := by
  unfold pairRate
  rw [Nat.gcd_comm,sum_comm]
  simp_rw [aligned_swap]
  exact congrArg (· / _) (sum_congr rfl fun m _ =>
    sum_congr rfl fun n _ => by rw [mul_comm (f n)])

lemma aligned_meets (h : aligned v w n m z) :
    meets (red v w) (red w v) z n := by
  have hd : red v w ∣ pitch v w := by rw [pitch_swap,pitch];exact dvd_mul_left ..
  unfold meets
  rw [← Nat.cast_mul]
  have h1 : (red v w:ℤ) ∣ ↑(red v w*m) := by rw [Nat.cast_mul]; exact dvd_mul_right ..
  exact (dvd_sub_left h1).mp (dvd_trans (by exact_mod_cast hd : (red v w:ℤ) ∣ pitch v w) h)

lemma aligned_unique (hv : 0 < v) (hm : m ∈ range w) (hi : i ∈ range w)
    (h : aligned v w n m z) (h' : aligned v w n i z) : m = i := by
  have h0 := dvd_sub h h'
  rw [sub_sub_sub_cancel_left,Nat.cast_mul,Nat.cast_mul,← mul_sub,
    pitch_swap,pitch,Nat.cast_mul,mul_comm (w:ℤ)] at h0
  have ha : (red v w:ℤ) ≠ 0 := by exact_mod_cast (red_pos hv w).ne'
  have he : m ≡ i [MOD w] := Nat.modEq_iff_dvd.mpr ((mul_dvd_mul_iff_left ha).mp h0)
  exact he.eq_of_lt_of_lt (mem_range.mp hm) (mem_range.mp hi)

lemma pairRate_row (hv : 0 < v) (F : Labels D v f) (G : Labels D w g) (n : ℕ) (z : ℤ) :
    ∑ m ∈ range w, (f n * g m) * bit (aligned v w n m z) ≤ bit (meets (red v w) (red w v) z n) := by
  by_cases h : ∃ m ∈ range w, aligned v w n m z
  · obtain ⟨m,hm,h⟩ := h
    rw [sum_eq_single_of_mem m hm]
    · rw [bit_on h,bit_on (aligned_meets h),mul_one]
      exact mul_le_one₀ (F.hi _) (G.lo _) (G.hi _)
    intro i hi hne
    rw [bit_off (show ¬aligned v w n i z from fun a => hne (aligned_unique hv hi hm a h)),
      mul_zero]
  push_neg at h
  rw [sum_eq_zero (fun i hi => by rw [bit_off (h i hi),mul_zero])]
  exact bit_nn _

lemma pairRate_bounds (hv : 0 < v) (F : Labels D v f) (G : Labels D w g) (z : ℤ) :
    0 ≤ pairRate v w f g z ∧ pairRate v w f g z ≤ 1 := by
  unfold pairRate
  constructor
  · exact div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      mul_nonneg (mul_nonneg (F.lo _) (G.lo _)) (bit_nn _)) (Nat.cast_nonneg _)
  have hg := Nat.gcd_pos_of_pos_left w hv
  rw [div_le_iff₀ (by positivity),one_mul]
  apply le_trans (sum_le_sum fun n _ => pairRate_row hv F G n z)
  rw [sum_meets (red_pos hv w) (red_cop hv w) (red_dvd ..),div_le_iff₀
    (by exact_mod_cast red_pos hv w : (0:ℝ) < red v w),mul_comm]
  exact_mod_cast (red_mul v w).ge

end Runner
