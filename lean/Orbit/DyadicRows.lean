import Orbit.ThickSum
import Orbit.GroupDirections

noncomputable section
open Finset
namespace Runner
namespace Directions
open Rational

variable {C : Chart} {h i j D : ℕ}

lemma split_scale (hh : 3 ≤ h) (hd : 0 < D) (i : ℕ) :
    scale h (2^i) D ≤ 2 * bp (2*i/h) * weight h D := by
  have hp : (0:ℝ) < h := by exact_mod_cast (by omega : 0 < h)
  have ht : (1:ℝ) ≤ h := by exact_mod_cast (by omega : 1 ≤ h)
  have hx : (0:ℝ) < D := by exact_mod_cast hd
  have he : weight h D = bp (bits D * (-1/(h:ℝ))) := by
    rw [← bp_rpow,bp_bits hx];rfl
  rw [scale,bits_cast,he,← bp_one,← bp_add,← bp_add,bp_le]
  field_simp
  linarith only [ht]

lemma dyadic_cost (j : ℕ) : cost (2^j) ≤ j+2 := by
  rw [cost,bp_cast,Real.log_mul (by norm_num) (bp_pos _).ne',log_bp]
  linarith only [logTwoHi,mul_nonneg (Nat.cast_nonneg (α:=ℝ) j)
    (sub_nonneg.mpr (show Real.log 2 ≤ 1 by linarith only [logTwoHi])),
    Nat.cast_nonneg (α:=ℝ) j]

lemma scales_total (hg : 3 ≤ h) (he : h ≤ 4) {I : Finset ℕ}
    (ht : ∀ n ∈ I, Thick h n) (hm : ∀ n ∈ I, n ≤ (2^j)^2) (i : ℕ) :
    ∑ D ∈ I, scale h (2^i) D ≤ 500 * bp (2*i/h) * (j+2) := by
  refine le_trans (sum_le_sum fun D hD => split_scale hg (ht D hD).1 i) ?_
  rw [← mul_sum]
  refine le_trans (mul_le_mul_of_nonneg_left (thick_sum hg he ht hm)
    (by have := bp_pos (2*i/h);positivity)) ?_
  rw [Nat.cast_pow,bp_cast,Real.log_pow,log_bp]
  push_cast
  have hv : 1+(2:ℝ)*(j*Real.log 2) ≤ 2*(j+2) := by
    linarith only [mul_le_mul_of_nonneg_left
      (show Real.log 2 ≤ 1 by linarith only [logTwoHi]) (Nat.cast_nonneg (α:=ℝ) j)]
  linarith only [mul_le_mul_of_nonneg_left hv (bp_nn (2*i/h))]

lemma row_total (P₀ : Rational.P) (hg : 3 ≤ h) (he : h ≤ 4) (hj : i ≤ j)
    {I : Finset (Leaf C h (2^i) (2^j))} (hi : Distinct I) :
    (I.card:ℝ) ≤ 2^26 * (j+2)^2 * bp (2*i/h) := by
  let B := I.image Leaf.D
  have hb (D : ℕ) (hd : D ∈ B) : Thick h D ∧ Room h (2^i) (2^j) D := by
    obtain ⟨l,_,rfl⟩ := mem_image.mp hd
    exact ⟨l.data.initial,by omega,he,by positivity,Nat.pow_le_pow_right (by decide) hj,
      l.dpos,l.data.small⟩
  have hw (D : ℕ) (hd : D ∈ B) : D ≤ (2^j)^2 := by
    have b := (hb D hd).2
    have := b.initial.trans (Nat.pow_le_pow_left b.rangeW 2)
    omega
  have hf := scales_total hg he (fun D hd => (hb D hd).1) hw i
  refine le_trans (card_groups Leaf.D B
    (fun D => 2^17*scale h (2^i) D*cost (2^j)) (fun _ hl => mem_image_of_mem _ hl)
    (fun _ hd _ hj' => initial_count P₀ (hb _ hd).2 (hi.sub hj'))) ?_
  rw [← sum_mul,← mul_sum]
  have hn := cost_ge (show 0 < 2^j by positivity)
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hf (by norm_num)) (dyadic_cost j)
    (by linarith) (by have := bp_pos (2*i/h);positivity)).trans ?_
  linarith only [mul_nonneg (sq_nonneg ((j:ℝ)+2)) (bp_nn (2*i/h))]

end Directions
end Runner
