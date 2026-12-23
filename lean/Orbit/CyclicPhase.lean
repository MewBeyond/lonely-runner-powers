import Orbit.LiftProgression
import Orbit.RootSum

noncomputable section
open Finset
namespace Runner
namespace Graphs
open scoped ComplexConjugate
variable {n : ℕ} [NeZero n]

def phase (r : ℕ) (x : ZMod n) := rootC n (r*x.val)

lemma phase_nat (r : ℕ) (x : ZMod n) {z : ℤ}
    (hz : (z:ZMod n) = r*x) : phase r x = rootC n z := by
  apply rootC_congr (NeZero.pos n)
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_mul,
    Int.cast_natCast,Int.cast_natCast,ZMod.natCast_zmod_val,hz,sub_self]

lemma phase_add (r : ℕ) (x y : ZMod n) : phase r (x+y) = phase r x * phase r y := by
  unfold phase
  rw [← rootC_add]
  apply phase_nat
  simp only [Int.cast_add,Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val,mul_add]

lemma phase_neg (r : ℕ) (x : ZMod n) : phase r (-x) = conj (phase r x) := by
  unfold phase
  rw [← rootC_neg]
  exact phase_nat r _ (by simp)

lemma phase_zero (x : ZMod n) : phase 0 x = 1 := by
  simp [phase,rootC]

omit [NeZero n] in
lemma phase_norm (r : ℕ) (x : ZMod n) : ‖phase r x‖ = 1 := rootC_norm ..

lemma phase_total (x : ZMod n) :
    ∑ r ∈ range n, phase r x = if x = 0 then (n:ℂ) else 0 := by
  unfold phase
  simp only [rootC_total (NeZero.pos n),← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_natCast,
    ZMod.natCast_zmod_val]

def amp (B : Finset (ZMod n)) (r : ℕ) : ℝ := ‖∑ x ∈ B, phase r x‖^2

omit [NeZero n] in
lemma amp_nn (B : Finset (ZMod n)) (r : ℕ) : 0 ≤ amp B r := sq_nonneg _

lemma amp_at_zero (B : Finset (ZMod n)) : amp B 0 = (B.card:ℝ)^2 := by
  simp only [amp,phase_zero,sum_const,nsmul_eq_mul,mul_one,Complex.norm_natCast]

lemma amp_pairs (B : Finset (ZMod n)) (r : ℕ) :
    (amp B r:ℂ) = ∑ x ∈ B, ∑ y ∈ B, phase r (x-y) := by
  rw [amp,Complex.sq_norm,← Complex.mul_conj,map_sum,sum_mul]
  simp only [mul_sum,sub_eq_add_neg,phase_add,phase_neg]

lemma amp_sum (B : Finset (ZMod n)) :
    ∑ r ∈ range n, amp B r = (n:ℝ)*B.card := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp_rw [amp_pairs]
  rw [sum_comm]
  have hh (x : ZMod n) (hx : x ∈ B) :
      ∑ r ∈ range n, ∑ y ∈ B, phase r (x-y) = (n:ℂ) := by
    rw [sum_comm]
    simp [phase_total,sub_eq_zero,hx]
  rw [sum_congr rfl hh,sum_const,nsmul_eq_mul,mul_comm]
  push_cast;rfl

end Graphs
end Runner
