import Orbit.StepShift

noncomputable section
open Finset
namespace Runner
variable {η T s d k M W Z : ℝ} {I J : Tile} {v w D : ℕ} {f g : ℕ → ℝ}

def tileBudget (M η : ℝ) := (1+2/η)*M^2
def pairTariff (D : ℕ) (k Z : ℝ) (p : ℕ × ℕ) :=
  if (high p.1 p.2:ℝ) ≤ k*Z then 2 else 5*divBudget*D*farCost k p

lemma tileBudget_pos (hm : 0 < M) (hη : 0 < η) : 0 < tileBudget M η := by
  unfold tileBudget;positivity

lemma shift_cost (P : Placement k M v w I J)
    (hD : 0 < D) (F : Labels D v f) (G : Labels D w g)
    (H : Step η T) (hd : |d| ≤ 2) :
    spanAt k M T d v w * shiftError η T d v w f g I J ≤
      tileBudget M η * windowCost D v w (spanAt k M T d v w) / k^2 := by
  let C := windowCost D v w (spanAt k M T d v w)
  let E := shiftError η T d v w f g I J
  have hc : 0 < C := windowCost_pos _ _ _ (H.currency P hd).1
  have h1 : spanCost k M v w * E ≤ M^2/k^2*C := by
    apply le_trans (mul_le_mul_of_nonneg_left (shift_fixed P hD F G H hd) P.span_pos.le)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right P.height_length hc.le
  have h2 : (pitch v w:ℝ) * (|d| * (η*T) * E) ≤ M^2/k^2*C := by
    apply le_trans (mul_le_mul_of_nonneg_left (shift_general P hD F G H hd) P.qpos.le)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right P.product_length hc.le
  change spanAt k M T d v w * E ≤ tileBudget M η * C / k^2
  unfold spanAt tileBudget
  have he := H.ep
  have hk := P.kpos
  field_simp at h1 h2 ⊢
  linarith only [mul_le_mul_of_nonneg_left h1 he.le,h2]

lemma scale_large (ha : 0 < v) (hb : 0 < w) (hD : 0 < D) (hw : 1 ≤ W) :
    2 ≤ scaleDiff D W (red v w) (red w v) := by
  have h0 := add_le_add (delay_one (red_pos hb v)) (delay_one (red_pos ha w))
  unfold scaleDiff
  have he := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le divBudget_one
      (show (1:ℝ) ≤ D by exact_mod_cast hD))
    (Real.one_le_rpow hw (by norm_num [alpha] : 0 ≤ 1-alpha))
  apply le_trans _ (le_mul_of_one_le_left (by linarith only [h0]) he)
  linarith only [h0]

lemma power_transfer (hk : 0 < k) (hm : 1 ≤ M) (hv : 0 < v)
    (h : spanCost k M v w ≤ W) :
    W^(1-alpha) ≤ W*(k/high v w)^alpha := by
  have hh : (0:ℝ) < high v w := by exact_mod_cast high_pos hv w
  have hu : (high v w:ℝ)/k ≤ W := le_trans (div_le_div_of_nonneg_right
    (le_mul_of_one_le_left hh.le hm) hk.le) h
  have hW := lt_of_lt_of_le (div_pos hh hk) hu
  have ht : 1/W ≤ k/high v w := (div_le_div_iff₀ hW hh).mpr
    (by rw [one_mul,mul_comm k];exact (div_le_iff₀ hk).mp hu)
  have hg := Real.rpow_le_rpow (by positivity) ht (by norm_num [alpha] : 0 ≤ alpha)
  rw [Real.div_rpow zero_le_one hW.le,Real.one_rpow] at hg
  rw [Real.rpow_sub hW,Real.rpow_one,div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left hg hW.le

lemma tariff_covers (hk : 0 < k) (hm : 1 ≤ M) (hv : 0 < v) (hw : 0 < w)
    (hD : 0 < D) (hz : 1 ≤ Z) (h : spanCost k M v w ≤ W) :
    windowCost D v w W ≤ W * pairTariff D k Z (v,w) := by
  unfold pairTariff windowCost
  simp only
  split
  next h0 => rw [mul_comm W (2:ℝ)];exact min_le_left ..
  next h0 =>
    have hu : 1 ≤ W := by
      have he : Z ≤ (high v w:ℝ)/k := (le_div_iff₀' hk).mpr (le_of_not_ge h0)
      exact hz.trans (he.trans (le_trans (div_le_div_of_nonneg_right
        (le_mul_of_one_le_left (Nat.cast_nonneg _) hm) hk.le) h))
    apply le_trans (min_le_right ..)
    apply le_trans (b:=5*scaleDiff D W (red v w) (red w v)) (by
      linarith only [scale_large hv hw hD hu])
    unfold scaleDiff farCost pairDelay
    have h1 := delay_one (red_pos hv w)
    have h2 := delay_one (red_pos hw v)
    have := divBudget_pos
    dsimp only
    linarith only [mul_le_mul_of_nonneg_left (power_transfer hk hm hv h)
      (by positivity : 0 ≤ 5*divBudget*D*(delay (red w v) + delay (red v w)))]

theorem shift_estimate (P : Placement k M v w I J)
    (hD : 0 < D) (F : Labels D v f) (G : Labels D w g)
    (H : Step η T) (hd : |d| ≤ 2) (hz : 1 ≤ Z) :
    shiftError η T d v w f g I J ≤ tileBudget M η * pairTariff D k Z (v,w) / k^2 := by
  have ht := H.pos
  have hu : spanCost k M v w ≤ spanAt k M T d v w := by
    unfold spanAt
    exact le_add_of_nonneg_right (by positivity)
  have hl := tariff_covers P.kpos P.hm P.hv P.hw hD hz hu
  apply le_of_mul_le_mul_left _ (H.currency P hd).1
  apply le_trans (shift_cost P hD F G H hd)
  rw [← mul_div_assoc,mul_left_comm (spanAt ..)]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hl (tileBudget_pos P.mpos H.ep).le) (sq_nonneg _)
end Runner
