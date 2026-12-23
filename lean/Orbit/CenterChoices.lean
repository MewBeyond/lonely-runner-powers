import Orbit.Offered

noncomputable section
open Finset
namespace Runner
namespace Sectors
open Directions Rational

variable {h i j v w : ℕ} {I : Finset ℕ}

theorem feasible_count (P₀ : Rational.P) (e : Level h j) (hi : i ≤ j)
    (hv : 0 < v) (ht : ∀ Z ∈ I, Feasible h i j v w Z) :
    (I.card:ℝ) ≤ 2^26*(j+2)^2*bp (2*i/h) := by
  unfold Feasible at ht
  choose! r F hf hr hc ha using ht
  apply Directions.count P₀ e.active.ge e.active.le hi (base_prim hv w)
    (fun Z => mult (F Z) (r Z)) ha
  intro Z hx Y hy eqn
  rw [mult_wedge] at eqn
  have hp (a) (g : a ∈ I) : 0 < (F a:ℤ) := Int.natCast_pos.mpr (hf a g)
  have he := (mul_eq_zero.mp eqn).resolve_left (mul_pos (hp Z hx) (hp Y hy)).ne'
  rw [← hc Z hx,← hc Y hy]
  exact prim_center (hr Z hx) (hr Y hy) he v w

theorem price_at (P₀ : Rational.P) (e : Level h j) (hi : i ≤ j) (hv : 0 < v)
    (H : ValGap h I) (hs : PosSet I)
    (ht : ∀ z ∈ I, ∃ Z, Offer h i j v w z Z) :
    (I.card:ℝ) ≤ 2^26*(j+2)^2*bp (2*i/h)*columns h j (reducedPrice h i j) := by
  choose! f hf using ht
  have he (Z) (hz : Z ∈ I.image f) : 0 < Z ∧ Feasible h i j v w Z := by
    obtain ⟨z,g,rfl⟩ := mem_image.mp hz
    exact ⟨(hf z g).1,(hf z g).2.1⟩
  have hc := feasible_count P₀ e hi hv (fun Z hz => (he Z hz).2)
  refine le_trans (card_equal_groups f (I.image f) (fun _ g => mem_image_of_mem _ g) ?_)
    (mul_le_mul_of_nonneg_right hc (mul_nonneg (by positivity) (bp_nn _)))
  intro Z hz J hj hj'
  have g (z) (hp : z ∈ J) := hj' z hp ▸ hf z (hj hp)
  exact limit e (H.sub hj) (hs.sub hj) (he Z hz).1 (fun _ h => (g _ h).2.2.1)
    (fun _ h => (g _ h).2.2.2)

end Sectors
end Runner
