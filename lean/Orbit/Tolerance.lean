import Orbit.TileCost

noncomputable section
open Finset
namespace Runner
open Filter

def errorSum (D : ℕ) (M η Z e : ℝ) :=
  tileBudget M η * (2*e+5*divBudget*D*tailBudget*Z^(-(1/32):ℝ))

variable {k M Z e η ε : ℝ} {D : ℕ} {S : Finset ℕ}

lemma total_tariff (hs : PosSet S) (hk : 0 < k) (hn : (S.card:ℝ) ≤ k)
    (hz : 1 ≤ Z) (he : Few k Z e S) (D : ℕ) :
    ∑ p ∈ S ×ˢ S, pairTariff D k Z p ≤
    (2*e+5*divBudget*D*tailBudget*Z^(-(1/32):ℝ))*k^2 := by
  have h0 : 0 < Z := zero_lt_one.trans_le hz
  unfold pairTariff
  rw [sum_ite,sum_const,nsmul_eq_mul]
  simp only [not_le]
  rw [← mul_sum]
  have hd := divBudget_pos
  change ((lowPairs k Z S).card:ℝ) ≤ e*k^2 at he
  have h1 := mul_le_mul_of_nonneg_left (far_estimate hs hk hn h0)
    (by positivity : 0 ≤ 5*divBudget*D)
  unfold farPairs at h1
  unfold lowPairs at he
  linarith only [h1,he]

lemma total_error (hs : PosSet S) (hk : 0 < k) (hn : (S.card:ℝ) ≤ k)
    (hz : 1 ≤ Z) (he : Few k Z e S) (hM : 0 < M) (hη : 0 < η) (D : ℕ) :
    (∑ v ∈ S, ∑ w ∈ S, tileBudget M η * pairTariff D k Z (v,w) / k^2) ≤
    errorSum D M η Z e := by
  rw [← sum_product',← sum_div,← mul_sum]
  apply le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (total_tariff hs hk hn hz he D) (tileBudget_pos hM hη).le) (sq_nonneg k))
  unfold errorSum
  rw [← mul_assoc,mul_div_cancel_right₀ _ (by positivity)]

lemma choose_tolerance (hM : 0 < M) (hη : 0 < η) (D : ℕ) (hε : 0 < ε)
    (A B : ℝ) (hb : 0 < B) :
    ∃ Z e, 1 ≤ Z ∧ A ≤ Z ∧ 0 < e ∧ e ≤ B ∧ errorSum D M η Z e ≤ ε := by
  let C := tileBudget M η
  have hc : 0 < C := tileBudget_pos hM hη
  have h := (tendsto_rpow_neg_atTop (show (0:ℝ) < 1/32 by norm_num)).const_mul
    (C*(5*divBudget*D*tailBudget))
  rw [mul_zero] at h
  obtain ⟨Z,h1,h2,h3⟩ :=
    ((eventually_ge_atTop (1:ℝ)).and ((eventually_ge_atTop A).and
      (h.eventually_le_const (show 0 < ε/2 by positivity)))).exists
  let e := min B (ε/(4*C))
  have he : 0 < e := by unfold e; positivity
  refine ⟨Z,e,h1,h2,he,min_le_left ..,?_⟩
  have he' : e* (4*C) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  unfold errorSum
  unfold C at *
  linarith only [h3,he']
end Runner
