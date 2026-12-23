import Orbit.FejerKernel

noncomputable section
open Finset
namespace Runner
namespace Trio
open scoped ComplexConjugate

def band (N : ℕ) := Icc (-(N:ℤ)) (N:ℤ)
def hits (N : ℕ) (n : ℤ) :=
  ∑ a ∈ range N, ∑ b ∈ range N, if n=(a:ℤ)-b then (1:ℝ) else 0
def weight (N : ℕ) (n : ℤ) := hits N n / N

variable {N : ℕ} {n : ℤ}

lemma band_iff : n ∈ band N ↔ |n| ≤ N := by rw [band,mem_Icc,abs_le]
lemma zero_mem_band (N : ℕ) : 0 ∈ band N := band_iff.mpr (by simp)
lemma diff_band {a b : ℕ} (ha : a ∈ range N) (hb : b ∈ range N) :
    (a:ℤ)-b ∈ band N := by
  rw [band_iff,abs_le]
  rw [mem_range] at ha hb
  omega

lemma hits_bounds (N : ℕ) (n : ℤ) : 0 ≤ hits N n ∧ hits N n ≤ N := by
  constructor
  · exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> norm_num
  have h (a : ℕ) : ∑ b ∈ range N, (if n=(a:ℤ)-b then (1:ℝ) else 0) ≤ 1 := by
    by_cases g : ∃ b ∈ range N, n=(a:ℤ)-b
    · obtain ⟨b,hb,e⟩ := g
      rw [sum_eq_single_of_mem b hb,if_pos e]
      intro b' _ e'
      exact if_neg (by omega)
    rw [sum_eq_zero (fun b hb => if_neg fun e => g ⟨b,hb,e⟩)]
    norm_num
  exact (sum_le_sum (s:=range N) fun a _ => h a).trans_eq (by simp)

lemma weight_range (hp : 0 < N) (n : ℤ) : 0 ≤ weight N n ∧ weight N n ≤ 1 :=
  ⟨div_nonneg (hits_bounds N n).1 (by positivity),
    (div_le_one (Nat.cast_pos.mpr hp)).mpr (hits_bounds N n).2⟩

lemma weight_zero (hp : 0 < N) : weight N 0 = 1 := by
  have h (a : ℕ) (ha : a ∈ range N) :
      ∑ b ∈ range N, (if (0:ℤ)=(a:ℤ)-b then (1:ℝ) else 0) = 1 := by
    rw [sum_eq_single_of_mem a ha]
    · simp
    intro b _ hb
    exact if_neg (by omega)
  have g := sum_congr (rfl : range N=range N) h
  rw [weight,hits,g,sum_const,card_range,nsmul_eq_mul,mul_one,div_self (by positivity)]

lemma hits_cast (N : ℕ) (n : ℤ) (t : ℝ) :
    (hits N n:ℂ) * spin n t =
    ∑ a ∈ range N, ∑ b ∈ range N, if n=(a:ℤ)-b then spin n t else 0 := by
  simp only [hits,Complex.ofReal_sum,sum_mul]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by split <;> simp

lemma series_sq (N : ℕ) (t : ℝ) :
    (↑(‖series N t‖^2):ℂ) = ∑ n ∈ band N, (hits N n:ℂ)*spin n t := by
  rw [Complex.sq_norm,← Complex.mul_conj]
  simp_rw [hits_cast,sum_comm (s:=band N) (t:=range N)]
  rw [series,map_sum,sum_mul]
  simp only [mul_sum,spin_conj,spin_add]
  refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
  rw [sum_ite_eq',if_pos (diff_band ha hb),sub_eq_add_neg]

lemma kernel_expansion (N : ℕ) (t : ℝ) :
    (kernel N t:ℂ) = ∑ n ∈ band N, (weight N n:ℂ)*spin n t := by
  rw [kernel,Complex.ofReal_div,series_sq,sum_div]
  exact sum_congr rfl fun _ _ => by rw [weight,Complex.ofReal_div,div_mul_eq_mul_div]

end Trio
end Runner
