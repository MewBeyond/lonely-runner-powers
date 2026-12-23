import Orbit.Nodes

noncomputable section
open Finset
namespace Runner
open MeasureTheory

def fee (k : ℝ) (S : Finset ℕ) (c : ℕ → ℝ) (v : ℕ) (n : ℤ) (e y : ℝ) :=
  rad k v * chi (own k S c v) (peg k c v n e y)

variable {k a b e x y : ℝ} {v : ℕ} {c : ℕ → ℝ} {S : Finset ℕ} {n : ℤ}

lemma fee_Band (k : ℝ) (S : Finset ℕ) (c : ℕ → ℝ) (v : ℕ) (n : ℤ) (e a b : ℝ) :
    Band a b (fee k S c v n e) := by
  have h : Measurable (peg k c v n e) := by unfold peg reach;fun_prop
  refine Band.bound (measurable_const.mul ((chi_meas (own_meas ..)).comp h)) |rad k v| ?_
  intro y _
  unfold fee
  rcases chi_cases (own k S c v) (peg k c v n e y) with h|h <;> rw [h] <;> simp

lemma peg_deriv (k : ℝ) (v : ℕ) (n : ℤ) (e : ℝ) (c : ℕ → ℝ) (hy : 0 < y) :
    HasDerivAt (peg k c v n e) (-(e*rad k v)/y^2) y := by
  have H := ((hasDerivAt_const y (rad k v)).div (hasDerivAt_id' y) hy.ne').const_mul e
  convert H.const_add (node c v n) using 1
  ring

lemma peg_inj (hk : 0 < k) (hv : 0 < v) (he : |e| = 1)
    (c : ℕ → ℝ) (n : ℤ) : Function.Injective (peg k c v n e) := by
  intro x y h
  have he' : e ≠ 0 := by intro h; simp [h] at he
  simp only [peg,reach,div_eq_mul_inv,add_right_inj,mul_right_inj' he',
    mul_right_inj' (rad_pos hk hv).ne',inv_inj] at h
  exact h

lemma fee_identity (hk : 0 < k) (hv : 0 < v) (he : |e| = 1)
    (hy : 1/k < y) (hu : y < b)
    (S : Finset ℕ) (c : ℕ → ℝ) (n : ℤ) :
    fee k S c v n e y = |-(e*rad k v)/y^2| • share k b S c v (peg k c v n e y) := by
  have hy' : 0 < y := lt_trans (by positivity) hy
  have hd := peg_dist hk hv hy he c n
  have hd' : 1/b < distV k c v (peg k c v n e y) :=
    (one_div_lt_one_div_of_lt hy' hu).trans_eq hd.symm
  have H : chi (own k S c v ∩ {t | 1/b < distV k c v t}) (peg k c v n e y) =
      chi (own k S c v) (peg k c v n e y) := by
    classical
    simp only [chi,Set.indicator,Set.mem_inter_iff,Set.mem_setOf_eq,hd',and_true]
  rw [smul_eq_mul,fee,share,H,hd,abs_div,abs_neg,abs_mul,he,
    abs_of_pos (rad_pos hk hv),abs_of_pos (sq_pos_of_pos hy')]
  field_simp

lemma fee_image (hk : 0 < k) (hv : 0 < v) (he : |e| = 1)
    (ha : 1/k ≤ a) (_hab : a ≤ b) (S : Finset ℕ) (c : ℕ → ℝ) (n : ℤ) :
    avg a b (fee k S c v n e) =
    ∫ x in peg k c v n e '' Set.Ioo a b, share k b S c v x := by
  have h : 0 < a := lt_of_lt_of_le (by positivity) ha
  rw [integral_image_eq_integral_abs_deriv_smul (f':=fun y => -(e*rad k v)/y^2)
    measurableSet_Ioo (fun y hy => (peg_deriv k v n e c (h.trans hy.1)).hasDerivWithinAt)
    (peg_inj hk hv he c n).injOn]
  exact avg_congr fun y hy => fee_identity hk hv he (ha.trans_lt hy.1) hy.2 S c n

lemma fee_half (hk : 0 < k) (hv : 0 < v) (he : |e| = 1)
    (ha : 1/k ≤ a) (hab : a ≤ b) (S : Finset ℕ) (c : ℕ → ℝ) (n : ℤ)
    {l u : ℝ} (h : ∀ r, 0 < r → r < halfCell v →
      node c v n + e*r ∈ Set.Ioo l u) :
    avg a b (fee k S c v n e) ≤ avg l u (share k b S c v) := by
  rw [fee_image hk hv he ha hab]
  have h0 : 0 < a := lt_of_lt_of_le (by positivity) ha
  refine setIntegral_mono_set (avg_share (h0.trans_le hab) k S c v l u)
    (Filter.Eventually.of_forall (fun _ => share_nn ..)) (Filter.Eventually.of_forall ?_)
  rintro _ ⟨y,hy,rfl⟩
  exact h _ (reach_pos hk hv (h0.trans hy.1)) (reach_small hk hv (ha.trans_lt hy.1))

lemma avg_join {l x u : ℝ} {f : ℝ → ℝ} (h : l ≤ x) (g : x ≤ u)
    (hl : Band l x f) (hr : Band x u f) : avg l x f + avg x u f = avg l u f := by
  rw [avg,avg,avg,oo_integral h,oo_integral g,oo_integral (h.trans g)]
  exact intervalIntegral.integral_add_adjacent_intervals
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le h).mpr hl)
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le g).mpr hr)

def boundary (c : ℕ → ℝ) (v j : ℕ) := node c v j - halfCell v

lemma boundary_next (hv : 0 < v) (c : ℕ → ℝ) (j : ℕ) :
    boundary c v (j+1) = node c v j + halfCell v := by
  unfold boundary node halfCell
  push_cast
  field_simp
  ring

lemma boundary_last (hv : 0 < v) (c : ℕ → ℝ) :
    boundary c v v = boundary c v 0 + 1 := by
  unfold boundary node
  push_cast
  field_simp
  ring

lemma fee_one (hk : 0 < k) (hv : 0 < v) (ha : 1/k ≤ a) (hab : a ≤ b)
    (S : Finset ℕ) (c : ℕ → ℝ) (j : ℕ) :
    avg a b (fee k S c v j (-1)) + avg a b (fee k S c v j 1) ≤
      avg (boundary c v j) (boundary c v (j+1)) (share k b S c v) := by
  have hb : 0 < b := lt_of_lt_of_le (by positivity) (ha.trans hab)
  have hp := cell_pos hv
  rw [boundary_next hv, boundary,← avg_join (sub_le_self _ hp.le) (le_add_of_nonneg_right hp.le)
    (avg_share hb k S c v _ _) (avg_share hb k S c v _ _)]
  apply add_le_add
  · refine fee_half hk hv (by norm_num) ha hab S c j (fun r hr hx => ?_)
    exact ⟨by linarith,by linarith⟩
  refine fee_half hk hv (by norm_num) ha hab S c j (fun r hr hx => ?_)
  exact ⟨by linarith,by linarith⟩

def speedFee (k : ℝ) (S : Finset ℕ) (c : ℕ → ℝ) (v : ℕ) (y : ℝ) :=
  ∑ j ∈ range v, (fee k S c v j (-1) y + fee k S c v j 1 y)

lemma fee_band_speed (a b k : ℝ) (S : Finset ℕ) (c : ℕ → ℝ) (v : ℕ) :
    Band a b (speedFee k S c v) :=
  Band.sum (s:=range v) (F:=fun (j : ℕ) y => fee k S c v j (-1) y + fee k S c v j 1 y)
    (fun _ _ => (fee_Band ..).add (fee_Band ..))

lemma fee_speed (hk : 0 < k) (hv : 0 < v) (ha : 1/k ≤ a) (hab : a ≤ b)
    (S : Finset ℕ) (c : ℕ → ℝ) :
    avg a b (speedFee k S c v) ≤ turn (share k b S c v) := by
  have hb : 0 < b := lt_of_lt_of_le (by positivity) (ha.trans hab)
  have h : ∀ j, boundary c v j ≤ boundary c v (j+1) := by
    intro j
    rw [boundary_next hv, boundary];linarith [cell_pos hv]
  unfold speedFee
  rw [avg_sum (s:=range v) (F:=fun (j : ℕ) y => fee k S c v j (-1) y + fee k S c v j 1 y)
    (fun _ _ => (fee_Band ..).add (fee_Band ..))]
  trans ∑ j ∈ range v, ∫ x in boundary c v j..boundary c v (j+1), share k b S c v x
  · apply sum_le_sum
    intro j _
    rw [avg_add (fee_Band ..) (fee_Band ..), ← oo_integral (h j)]
    exact fee_one hk hv ha hab S c j
  rw [intervalIntegral.sum_integral_adjacent_intervals (fun j _ =>
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (h j)).mpr (avg_share hb k S c v _ _)),
    boundary_last hv,turn_period (share_per k b S c v) (boundary c v 0),oo_integral (by linarith)]

end Runner
