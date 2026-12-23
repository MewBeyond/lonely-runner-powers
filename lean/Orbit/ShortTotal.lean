import Orbit.ShortPulse
import Orbit.Deficit

noncomputable section
open Finset
namespace Runner

variable {D v w : ℕ} {S : Finset ℕ} {c : ℕ → ℝ}
  {k h Z t e a b y : ℝ}

lemma Lattice.pulse_total (hc : Lattice D S c) (hd : 0 < D) (hS : PosSet S)
    (hk : 0 < k) (hh : 0 < h) (ha : 0 < a) (hab : a ≤ b) (hZ : 0 < Z) (hf : Few k Z e S) :
    avg a b (totalBefore k h a S c) ≤ (b/a-1+16*b/Z)*(flow k h S ^ 2 /2) + D*e/2 := by
  have hb := ha.trans_le hab
  have h1 := sum_le_sum (s:=S) fun v hv => sum_le_sum (s:=S) fun w hw =>
    hc.pulse_integral hd hS hv hw hk hh ha hab hZ
  simp only [sum_add_distrib,← mul_sum,load_total,lowPairs_sum] at h1
  rw [avg_totalBefore hk hh hS]
  refine le_trans ?_ (h1.trans (add_le_add le_rfl ?_))
  · apply sum_le_sum
    intro v hv
    exact sum_le_sum_of_subset_of_nonneg (erase_subset v S)
      (fun w hw _ => avg_nn (fun _ _ => rate_nn hk hh (hS v hv) (hS w hw) ..))
  refine (mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ (D:ℝ)/(2*k^2))).trans ?_
  exact le_of_eq (by field_simp)

lemma core_grow (hk : 0 < k) (hh : 0 < h) (hS : PosSet S) (c : ℕ → ℝ)
    (hy : 0 < y) (hy' : y ≤ b) :
    area (cores k h S c y) ≤ area (cores k h S c b) + S.card*(1/y-1/b)/k := by
  have hb := hy.trans_le hy'
  have h0 := sub_nonneg.mpr (one_div_le_one_div_of_le hy hy')
  have he (v : ℕ) (hv : v ∈ S) : (v:ℝ)*(2*(inner k h v y - inner k h v b)) =
      (1/y-1/b)*(1-cap h v)/k := by
    have := hS v hv
    unfold inner reach rad
    field_simp
  have hm : ∀ v ∈ S, inner k h v b ≤ inner k h v y := by
    intro v hv
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (rad_pos hk (hS v hv)).le hy hy')
      (sub_nonneg.mpr (cap_le ..))
  refine (blanket_grow c hS hm).trans (add_le_add le_rfl ?_)
  rw [mul_div_assoc,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro v hv
  rw [he v hv]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_right h0
    (sub_le_self _ (cap_pos hh (hS v hv)).le)) hk.le

lemma avg_line0 (hu : a ≤ b) (s : ℝ) :
    avg a b (fun y => y*s) = (b^2-a^2)/2*s := by
  rw [avg_mul _ _ (fun y => y),avg_id hu]

lemma short_cover_avg (hc : Lattice D S c) (hd : 0 < D) (hS : PosSet S)
    (hk : 0 < k) (hh : 0 < h) (h1 : 1/k ≤ a) (hab : a ≤ b) (hZ : 0 < Z)
    (hf : Few k Z e S) :
    (b^2-a^2)/2 * (1-area (cores k h S c b)-S.card*(1/a-1/b)/k) ≤
      b^2*survival k S c (1/b) + ((b/a-1+16*b/Z)*(flow k h S ^ 2 /2) + D*e/2) := by
  have ha := (by positivity : 0 < 1/k).trans_le h1
  rw [← avg_line0 hab]
  refine le_trans (exposure hk hS h1 hab (Band.cont (by fun_prop) a b)
    (before_band hk hh hS a a b c) (h:=h) ?_ (fun _ hy =>
      pass_plain hk hh hS ha hy.1 c)) (add_le_add le_rfl
        (hc.pulse_total hd hS hk hh ha hab hZ hf))
  intro y hy
  have hy' := ha.trans hy.1
  have h2 := core_grow hk hh hS c hy' hy.2.le
  apply mul_le_mul_of_nonneg_left _ hy'.le
  have h3 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (sub_le_sub (one_div_le_one_div_of_le ha hy.1.le) (le_refl (1/b))) (Nat.cast_nonneg S.card))
    hk.le
  linarith only [h2,h3]

end Runner
