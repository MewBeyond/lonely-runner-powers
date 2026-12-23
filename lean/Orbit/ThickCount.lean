import Orbit.ThickSum
import Orbit.LogValues

noncomputable section
open Finset
namespace Runner
namespace Directions

variable {M h u : ℕ} {I : Finset ℕ}

lemma thick_count (hg : 3 ≤ h) (he : h ≤ 4)
    (ht : ∀ n ∈ I, Thick h n) (hm : ∀ n ∈ I, n ≤ M)
    {x : ℝ} (hx : (M:ℝ)=bp x) :
    (I.card:ℝ) ≤ (1+Real.log M)*125*bp (x/h) := by
  have hb : (I.card:ℝ) * bp (-(x/h)) ≤ ∑ n ∈ I, weight h n := by
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro i hi
    have hh : (i:ℝ) ≤ bp x := hx ▸ (Nat.cast_le.mpr (hm i hi) : (i:ℝ)≤M)
    have h₁ : (bp x)^(-1/(h:ℝ)) ≤ (i:ℝ)^(-1/(h:ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr (ht i hi).1) hh
        (div_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg _))
    rwa [bp_rpow, show x*(-1/(h:ℝ)) = -(x/h) by ring] at h₁
  rw [bp_neg,← div_eq_mul_inv] at hb
  exact (div_le_iff₀ (bp_pos _)).mp (hb.trans (thick_sum hg he ht hm))

lemma thick_small (ht : ∀ n ∈ I, Thick 3 n) (hm : ∀ n ∈ I, n ≤ (2^u)^2) :
    (I.card:ℝ) ≤ 2^26*(u+2)^2*bp (2*u/3) := by
  have he : (↑((2^u)^2:ℕ):ℝ)=bp (2*u) := by
    rw [Nat.cast_pow,bp_cast,bp_pow]
    push_cast;ring_nf
  have hc := thick_count (h:=3) le_rfl (by decide) ht hm he
  rw [he,log_bp] at hc
  push_cast at hc
  refine hc.trans (mul_le_mul_of_nonneg_right ?_ (bp_nn _))
  have h₀ := Nat.cast_nonneg (α:=ℝ) u
  nlinarith only [mul_le_mul_of_nonneg_left logTwoHi.le h₀,h₀,sq_nonneg (u:ℝ)]

end Directions
end Runner
