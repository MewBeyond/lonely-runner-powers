import Orbit.IntegerWindow

noncomputable section
open Finset
namespace Runner
variable {v w D : ℕ} {a b : ℤ} {f g : ℕ → ℝ} {x y W : ℝ}

lemma positive_discrepancy (hD : 0 < D) (hv : 0 < v) (hw : 0 < w)
    (F : Labels D v f) (G : Labels D w g) (hW : 0 < W) (h : a ≤ b) (hb : (b.toNat:ℝ) ≤ W) :
    |∑ i ∈ positiveWindow a b, residualRate v w f g i| ≤
      2 * scaleDiff D W (red v w) (red w v) := by
  have ha := (Nat.cast_le.mpr (Int.toNat_le_toNat h)).trans hb
  rw [positiveWindow,sum_sdiff_eq_sub (Icc_subset_Icc le_rfl (Int.toNat_le_toNat h)),two_mul]
  exact (abs_sub ..).trans (add_le_add (label_discrepancy hD hv hw F G hW hb)
    (label_discrepancy hD hv hw F G hW ha))

lemma window_discrepancy (hD : 0 < D) (hv : 0 < v) (hw : 0 < w)
    (F : Labels D v f) (G : Labels D w g) (hW : 0 < W)
    (hx : -W ≤ x) (hy : y ≤ W) (h : x ≤ y) :
    |∑ i ∈ window x y, residualRate v w f g i| ≤
      4 * scaleDiff D W (red v w) (red w v) := by
  have e (i : ℕ) : residualRate v w f g (-(i:ℤ)) = residualRate w v g f i := by
    rw [residualRate,residualRate,pairRate_swap,mul_comm]
  rw [window_split]
  simp_rw [e]
  obtain ⟨ha,hb⟩ := window_caps hW.le hx hy
  have ht := Int.floor_mono h
  have g1 := positive_discrepancy hD hv hw F G hW ht ha
  have g2 := positive_discrepancy hD hw hv G F hW (a:=-⌊y⌋-1) (by omega) hb
  have g3 : scaleDiff D W (red w v) (red v w) = scaleDiff D W (red v w) (red w v) := by
    unfold scaleDiff;rw [add_comm]
  rw [g3] at g2
  exact (abs_add_le ..).trans (by linarith only [g1,g2])

def windowCost (D v w : ℕ) (W : ℝ) :=
  min (2*W) (4*scaleDiff D W (red v w) (red w v) + 2)

lemma windowCost_pos (D v w : ℕ) (h : 0 < W) : 0 < windowCost D v w W := by
  have := divBudget_pos
  have hl := surcharge_nn (4/5) (red v w)
  have hr := surcharge_nn (4/5) (red w v)
  unfold windowCost scaleDiff delay
  positivity

lemma windowCost_flip (D v w : ℕ) (W : ℝ) : windowCost D v w W = windowCost D w v W := by
  unfold windowCost scaleDiff;rw [add_comm (delay ..)]

theorem window_bound (hD : 0 < D) (hv : 0 < v) (hw : 0 < w)
    (F : Labels D v f) (G : Labels D w g) (hW : 0 < W)
    (hx : -W ≤ x) (hy : y ≤ W) (h : x ≤ y) :
    |(∑ i ∈ window x y, pairRate v w f g i) - (y-x)*(labelMean v f * labelMean w g)| ≤
      windowCost D v w W := by
  have h0 := mul_nonneg F.mean_nn G.mean_nn
  have h1 := mul_le_one₀ (F.mean_le hv) G.mean_nn (G.mean_le hw)
  unfold windowCost
  refine le_min ?_ ?_
  · rw [abs_sub_le_iff]
    have e : ∑ i ∈ window x y, pairRate v w f g i ≤ 2*W := by
      apply le_trans _ (window_card hW.le hx hy)
      simpa using (sum_le_sum (s:=window x y) fun i _ => (pairRate_bounds hv F G i).2)
    have e' : 0 ≤ ∑ i ∈ window x y, pairRate v w f g i :=
      sum_nonneg fun _ _ => (pairRate_bounds hv F G _).1
    constructor <;> linarith only [hx,hy,e,e',mul_nonneg (sub_nonneg.mpr h) h0,
      mul_le_of_le_one_right (sub_nonneg.mpr h) h1]
  have he := window_discrepancy hD hv hw F G hW hx hy h
  simp only [residualRate,sum_sub_distrib,sum_const,nsmul_eq_mul] at he
  apply le_trans (abs_sub_le _ (↑(window x y).card*(labelMean v f * labelMean w g)) _)
  apply add_le_add he
  rw [← sub_mul,abs_mul,abs_of_nonneg h0]
  exact (mul_le_of_le_one_right (abs_nonneg _) h1).trans (window_error h)

end Runner
