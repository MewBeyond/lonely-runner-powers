import Orbit.Bills

noncomputable section
open Finset
namespace Runner

def allowance (k h e : ℝ) := h/k*e
def credit (k h e : ℝ) (v w n : ℕ) (y : ℝ) :=
  bit (meets (red v w) (red w v) 1 n) *
    (allowance k h e * (pane k h v w).clip e y)

variable {k h x y e a : ℝ} {v w n : ℕ}

lemma cred_le (hk : 0 < k) (hh : 0 < h) (he : 0 < e) (hv : 0 < v) (hw : 0 < w)
    (n : ℕ) (y : ℝ) : credit k h e v w n y ≤ allowance k h e := by
  have ha : 0 ≤ allowance k h e := by unfold allowance;positivity
  obtain ⟨cl,cr⟩ := (pane_proper hk hh hv hw).clip_bounds he y
  exact (mul_le_of_le_one_left (mul_nonneg ha cl) (bit_le _)).trans
    (mul_le_of_le_one_right ha cr)

lemma clip_dominated (hk : 0 < k) (hh : 0 < h) (he : 0 < e) (he' : e ≤ 1/2)
    (hv : 0 < v) (hw : 0 < w) (ht : cap h v < 1) (y : ℝ) :
    allowance k h e * (pane k h v w).clip e y ≤ (pane k h v w).bill 1 y / pitch v w := by
  let W := pane k h v w
  have g := pane_proper hk hh hv hw
  by_cases hy : y ∈ Set.Icc W.F W.A
  · let B := (pitch v w:ℝ)*h/k
    have hB : B = part h w v/k := by
      unfold B
      rw [pitch_eq,part,cap_eq h v ht]
      ring
    have hL : W.len = part h v w/k := len_unsat ht k
    have hD : W.len ≤ B := by
      rw [hB,hL]; exact div_le_div_of_nonneg_right (part_unsat ht) hk.le
    have hF : W.F-W.C = (B-W.len)/2 := by
      rw [hB,hL]
      simp only [W,pane,min_eq_left (part_unsat ht)]
      ring
    have hc : e*W.clip e y ≤ 1/2 :=
      (mul_le_of_le_one_right he.le (g.clip_bounds he y).2).trans he'
    have hsum : B * (e*W.clip e y) ≤ y-W.C := by
      have h0 := mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hD)
      linarith only [h0,hF,g.clip_small he hy]
    have hh' : (1:ℝ)*y ∈ Set.Icc W.F W.A := by rwa [one_mul]
    rw [Pane.bill_in hh',one_mul,le_div_iff₀ (by exact_mod_cast pitch_pos hv hw :
      (0:ℝ) < pitch v w)]
    refine le_trans (le_of_eq ?_) hsum
    unfold allowance B
    ring
  have h' : (1:ℝ)*y ∉ Set.Icc W.F W.A := by rwa [one_mul]
  rw [Pane.bill_out h',Pane.clip,chi_out hy,zero_mul,mul_zero,zero_div]

lemma credit_price (hk : 0 < k) (hh : 0 < h) (he : 0 < e) (he' : e ≤ 1/2)
    (hv : 0 < v) (hw : 0 < w) (ht : cap h v < 1) (a y : ℝ) (n : ℕ) :
    credit k h e v w n y ≤ priceAt k h a 0 v w n y := by
  trans quoteAt k h 0 v w n 1 y
  · rw [quoteAt,credit,label_zero,Int.cast_one]
    exact mul_le_mul_of_nonneg_left (clip_dominated hk hh he he' hv hw ht _) (bit_nn _)
  exact single_le_sum (f:=fun i => quoteAt k h 0 v w n i y)
    (fun _ _ => quote_nn hk hh hv hw ..) (bank_first ..)

def returnOne (k h e : ℝ) (v w : ℕ) (y : ℝ) :=
  4/45 * (e*cap h v/k) * (raiseBy (red v w)/co v w * (pane k h v w).clip e y)
def dues (k h e : ℝ) (v : ℕ) := 4/45 * (e*cap h v/k)

lemma credit_avg (hv : 0 < v) (ht : cap h v < 1) (k e y : ℝ) (w : ℕ) :
    ∑ n ∈ range v, sieveWt v n * credit k h e v w n y = returnOne k h e v w y := by
  simp only [credit,← mul_assoc (sieveWt v _)]
  rw [← sum_mul,sieve_meets (red_pos hv w) (red_dvd v w) (red_cop hv w),
    returnOne,allowance,cap_eq h v ht,co]
  ring

lemma dues_avg (ht : cap h v < 1) (k e : ℝ) :
    ∑ n ∈ range v, sieveWt v n * allowance k h e = dues k h e v := by
  rw [← sum_mul,sieve_total,dues,cap_eq h v ht,allowance]
  ring

lemma Band.right {f : ℝ → ℝ} {a b : ℝ} (hf : Band a b f) (c : ℝ) :
    Band a b (fun y => f y * c) := MeasureTheory.Integrable.mul_const hf c

lemma return_band (hk : 0 < k) (hh : 0 < h) (he : 0 < e)
    (hv : 0 < v) (hw : 0 < w) (a b : ℝ) : Band a b (returnOne k h e v w) :=
  (((pane_proper hk hh hv hw).clip_band he a b).scale _).scale _

end Runner
