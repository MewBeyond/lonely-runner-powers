import Orbit.FarPairs
import Orbit.Envelope

noncomputable section
open Finset
namespace Runner
namespace Trio
def extra : ℝ := 1/2^36
def retained : ℝ := 1-1/2^44
lemma extra_pos : 0 < extra := by norm_num [extra]
lemma retained_pos : 0 < retained := by norm_num [retained]

namespace World
def radius (A : World) := 1/(2^45 * A.k * (A.B:ℝ)^3 * A.L)

def cap (A : World) (s : ℝ) (i : ℕ) (a : Hue) :=
  mean (A.marked s i a)+extra/A.k

variable {A : World} {i : ℕ}
lemma radius_pos (A : World) : 0 < A.radius := by
  have := A.kpos
  have := A.B_pos
  have := A.L_pos
  unfold radius
  positivity

lemma radius_le (A : World) : A.radius ≤ 1/2 := by
  unfold radius
  refine one_div_le_one_div_of_le (by norm_num) ?_
  have h : (1:ℝ) ≤ A.k := by exact_mod_cast A.kp
  exact (show (2:ℝ) ≤ 2^45 by norm_num).trans (le_trans
    (le_trans (le_mul_of_one_le_right (by norm_num : (0:ℝ) ≤ 2^45) h)
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ A.B1 (n:=3))))
    (le_mul_of_one_le_right (by positivity) A.L1))

lemma retained_le (h : 1024 ≤ A.B) : retained ≤ 1-1/(2*A.N*A.radius:ℝ) := by
  have he : 2*A.N*A.radius = (2:ℝ)^16*A.B^3 := by
    have := A.kpos
    have := A.B_pos
    have := A.L_pos
    rw [A.Nval,radius]
    field_simp
  rw [he,retained]
  exact sub_le_sub_left (one_div_le_one_div_of_le (by norm_num)
    (le_trans (by norm_num : (2:ℝ)^44 ≤ 2^16*1024^3)
      (by have g : (1024:ℝ) ≤ A.B := by exact_mod_cast h
          gcongr))) _

lemma radius_size (A : World) : 4*A.spread*A.radius = 1/(2^42*A.k:ℝ) := by
  have := A.kpos
  have := A.B_pos
  have := A.L_pos
  rw [spread,radius]
  field_simp
  norm_num

lemma cap_nn (hi : i ∈ A.S) (s : ℝ) (a : Hue) : 0 ≤ A.cap s i a :=
  add_nonneg ((read (marked_ok hi s a)).nn fun _ => bit_nn _)
    (div_nonneg extra_pos.le A.k_nonneg)

lemma cap_bound (hi : i ∈ A.S) (s : ℝ) (a : Hue) : A.cap s i a ≤ 6/A.k := by
  exact (add_le_add_right (mark_mass hi s a) _).trans (by
    rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num [extra,level]) A.k_nonneg)

lemma cap_allowance (hi : i ∈ A.S) (s : ℝ) (a : Hue) :
    mean (A.marked s i a)+4*A.spread*A.radius ≤ A.cap s i a * retained := by
  rw [A.radius_size,cap,extra,retained]
  have g := mark_mass hi s a
  unfold level at g
  rw [show 1/(2^42*A.k:ℝ) = (1/2^42:ℝ)/A.k by rw [div_div]]
  have hh : (0:ℝ) ≤ 1/A.k := by positivity
  simp only [div_eq_mul_inv] at g hh ⊢
  linarith only [g,hh]

lemma cap_total (A : World) (s : ℝ) (a : Hue) :
    ∑ i ∈ A.S, A.cap s i a = A.raw s a+extra := by
  rw [raw]
  simp only [cap,sum_add_distrib,sum_const,nsmul_eq_mul,A.size,mul_div_cancel₀ _ A.kpos.ne']

lemma cap_total_bound (A : World) (s : ℝ) (a : Hue) : A.raw s a+extra ≤ 6 := by
  rw [← cap_total]
  exact (sum_le_sum fun i hi => cap_bound hi s a).trans_eq (by
    rw [sum_const,nsmul_eq_mul,A.size,mul_div_cancel₀ _ A.kpos.ne'])

end World
end Trio
end Runner
