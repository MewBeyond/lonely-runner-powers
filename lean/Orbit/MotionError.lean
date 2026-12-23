import Orbit.Observation

noncomputable section
open Finset
namespace Runner

variable {D : ℕ} {S : Finset ℕ} {f : Panel} {I : Schedule} {k M η T Z e : ℝ}

lemma pair_increase {a b c d r : ℝ} (hr : 0 ≤ r) (hc : 0 ≤ c)
    (hb : 0 ≤ b) (hc' : c ≤ 1) (hb' : b ≤ 1) (h : a ≤ c+r) (g : b ≤ d+r) :
    a*b ≤ c*d+2*r := by
  linarith only [mul_le_mul_of_nonneg_right h hb,mul_le_mul_of_nonneg_left g hc,
    mul_le_mul_of_nonneg_right hc' hr,mul_le_mul_of_nonneg_right hb' hr]

lemma Layout.lower_le (L : Layout D S k M f I) (h : 0 ≤ η) (i : Mark) (T : ℝ) :
    totalMass S f (kernelTile I i η T) ≤ totalMass S f I :=
  L.mass_sub fun v => ((I v).patch_inside T i).trans
    (Tile.contract_inside _ (mul_nonneg h (I v).len_nn))

theorem moving_moment (U : Setup D S k M η T Z e)
    (L : Layout D S k M f I) (hm : totalMass S f I ≤ 1) (i j : Mark) :
    |scan η T (distinctProd S (moving f I i) (moving f I j)) -
      targetMass S f I T i * targetMass S f I T j| ≤ errorSum D M η Z e + 4*η := by
  have H := U.aux
  have he := H.ep.le
  have hg : 0 ≤ 2*η := by positivity
  have h1 := mul_le_of_le_one_right hg hm
  have h2 := moving_readable S f I
  have h3 (i : Mark) := (L.target_le i T).trans hm
  have h4 (i : Mark) : 0 ≤ targetMass S f I T i := L.mass_nn _
  rw [abs_le]
  constructor
  · have g := (L.lower H i).pair (L.lower H j) H
      (flash_readable S f _ _) (h2 _) (flash_readable S f _ _) (h2 _)
    have gl := (abs_le.mp (decorrelate U L.labels L.labels
      (L.fit.inner he i T) (L.fit.inner he j T) (markTimes i j))).1
    have hx := pair_increase hg (L.mass_nn (kernelTile I i η T)) (h4 j)
      ((L.lower_le he i T).trans hm) (h3 j)
      ((L.lower_error i η T).trans (add_le_add le_rfl h1))
      ((L.lower_error j η T).trans (add_le_add le_rfl h1))
    linarith only [gl,g,hx]
  have g := (L.upper H i).pair (L.upper H j) H
    (h2 _) (flash_readable S f _ _) (h2 _) (flash_readable S f _ _)
  have gu := (abs_le.mp (decorrelate U L.labels L.labels
    (L.fit.outer he i T) (L.fit.outer he j T) (markTimes i j))).2
  have hx := pair_increase hg (h4 i) (L.mass_nn (envelope I j η T))
    (h3 i) ((L.upper_le he j T).trans hm)
    ((L.upper_error he i T).trans (add_le_add le_rfl h1))
    ((L.upper_error he j T).trans (add_le_add le_rfl h1))
  linarith only [gu,g,hx]

end Runner
