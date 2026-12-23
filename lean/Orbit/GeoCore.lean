import Orbit.GeoCross
import Orbit.Coupling

noncomputable section
open Finset
namespace Runner

variable {a b : Finset ℕ} {r : ℝ} {x y : ℕ → ℝ}

lemma cs_grid (a b : Finset ℕ) (f g : ℕ → ℕ → ℝ) :
    (∑ i ∈ a, ∑ j ∈ b, f i j * g i j)^2 ≤
      (∑ i ∈ a, ∑ j ∈ b, f i j ^ 2) * ∑ i ∈ a, ∑ j ∈ b, g i j ^ 2 := by
  have h := sum_mul_sq_le_sq_mul_sq (a ×ˢ b) (Function.uncurry f) (Function.uncurry g)
  simpa only [sum_product, Function.uncurry_apply_pair] using h

lemma left_geom (hy : ∑ i ∈ a, x i = 1) (hn : ∀ i ∈ a, 0 ≤ x i)
    (b : Finset ℕ) (hr : 0 ≤ r) (hr' : r < 1) :
    ∑ i ∈ a, ∑ j ∈ b, r ^ vgap i j * x i ≤ (1+r)/(1-r) := by
  simp only [← sum_mul]
  calc
    _ ≤ ∑ i ∈ a, ((1+r)/(1-r)) * x i :=
      sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (side_geom b i hr hr') (hn i hi)
    _ = _ := by rw [← mul_sum,hy,mul_one]

lemma mean_geom (hx : ∑ i ∈ a, x i = 1) (hxn : ∀ i ∈ a, 0 ≤ x i)
    (hy : ∑ j ∈ b, y j = 1) (hyn : ∀ j ∈ b, 0 ≤ y j)
    (hr : 0 ≤ r) (hr' : r < 1) :
    ∑ i ∈ a, ∑ j ∈ b, r ^ vgap i j * (x i + y j) / 2 ≤ (1+r)/(1-r) := by
  have hl := left_geom hx hxn b hr hr'
  have hu := left_geom hy hyn a hr hr'
  rw [sum_comm] at hu
  have he : (∑ i ∈ a, ∑ j ∈ b, r ^ vgap j i * y j) =
      ∑ i ∈ a, ∑ j ∈ b, r ^ vgap i j * y j :=
    sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [vgap_comm]
  rw [he] at hu
  simp only [mul_add,sum_add_distrib,← sum_div]
  linarith

lemma kernel_bound (hx : ∑ i ∈ a, x i = 1) (hxn : ∀ i ∈ a, 0 ≤ x i)
    (hy : ∑ j ∈ b, y j = 1) (hyn : ∀ j ∈ b, 0 ≤ y j)
    (hr : 0 ≤ r) (hr' : r < 1) :
    (∑ i ∈ a, ∑ j ∈ b, r ^ vgap i j * wt (x i) * wt (y j)) ^ 2 ≤
      (1+r^2)/(1-r^2) := by
  let f := fun i j => rad4 (x i) ^ 2 * rad4 (y j) ^ 2
  let g := fun i j => r ^ vgap i j * rad4 (x i) * rad4 (y j)
  have h : (∑ i ∈ a, ∑ j ∈ b, f i j ^ 2) = 1 := by
    calc
      _ = ∑ i ∈ a, ∑ j ∈ b, x i * y j := by
        refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
        unfold f
        rw [mul_pow, ← pow_mul, ← pow_mul]
        norm_num [rad4_four (hxn i hi),rad4_four (hyn j hj)]
      _ = _ := by simp only [← mul_sum,hy,mul_one,hx]
  have h2 : (∑ i ∈ a, ∑ j ∈ b, g i j ^ 2) ≤ (1+r^2)/(1-r^2) := by
    refine le_trans ?_ (mean_geom hx hxn hy hyn (sq_nonneg r)
      (pow_lt_one₀ hr hr' (by decide : (2:ℕ) ≠ 0)))
    refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
    unfold g
    rw [mul_pow,mul_pow,← pow_mul, Nat.mul_comm (vgap i j) 2,pow_mul,
        mul_assoc,mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith only [rad4_four (hxn i hi),rad4_four (hyn j hj),
      sq_nonneg (rad4 (x i)^2 - rad4 (y j)^2)]
  have e : (∑ i ∈ a, ∑ j ∈ b, r ^ vgap i j * wt (x i) * wt (y j)) =
      ∑ i ∈ a, ∑ j ∈ b, f i j * g i j := by
    refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
    unfold f g rad4
    rw [wt_root (hxn i hi),wt_root (hyn j hj)]
    ring
  rw [e]
  refine (cs_grid a b f g).trans ?_
  rw [h,one_mul]
  exact h2

end Runner
