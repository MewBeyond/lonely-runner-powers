import Orbit.BandChange

noncomputable section
open Finset
namespace Runner
open MeasureTheory

def placeWeight (a b z t : ℝ) := 1/z * chi (Set.Ioo (z*a) (z*b)) t
def pulse (k a b : ℝ) (c : ℕ → ℝ) (v w : ℕ) (t : ℝ) :=
  ∑ j ∈ bank k a c v w, placeWeight a b (label c v w j) t
def profile (k h a b : ℝ) (c : ℕ → ℝ) (v w : ℕ) (t : ℝ) :=
  pulse k a b c v w t * (t-(pane k h v w).C)

variable {k h a b z : ℝ} {c : ℕ → ℝ} {v w : ℕ}

lemma Pane.Proper.avg_eq {W : Pane} (hw : W.Proper) :
    avg W.F W.A (fun t => t-W.C) = W.energy := avg_line hw.top.le _

lemma Pane.transformed (W : Pane) (ha : a ≤ b) (hz : 0 < z) :
    avg a b (W.bill z) = avg W.F W.A (fun t => placeWeight a b z t * (t-W.C)) := by
  change avg a b (fun x => (fun y => chi (Set.Icc W.F W.A) y * (y-W.C)) (z*x)) = _
  rw [avg_dilate ha hz (fun y => chi (Set.Icc W.F W.A) y * (y-W.C)),avg_cross,← avg_scale]
  exact avg_congr fun _ _ => (mul_assoc ..).symm

lemma place_band (a b z c l u : ℝ) :
    Band l u (fun t => placeWeight a b z t * (t-c)) := by
  simp only [placeWeight,mul_assoc]
  exact ((Band.cont (continuous_id.sub continuous_const) l u).restrict measurableSet_Ioo).scale _

lemma profile_band (k h a b l u : ℝ) (c : ℕ → ℝ) (v w : ℕ) :
    Band l u (profile k h a b c v w) := by
  unfold profile pulse
  simp_rw [Finset.sum_mul]
  exact Band.sum (s:=bank k a c v w) (F:=fun j t =>
    placeWeight a b (label c v w j) t * (t-(pane k h v w).C)) (fun _ _ => place_band ..)

lemma harmonic_formula (hk : 0 < k) (hh : 0 < h) (ha : a ≤ b) (hv : 0 < v) (hw : 0 < w)
    (c : ℕ → ℝ) :
    avg a b (rate k h a c v w) =
      avg (pane k h v w).F (pane k h v w).A (profile k h a b c v w) /
        (co v w * co w v) := by
  have hq := pane_proper hk hh hv hw
  unfold rate profile pulse
  simp_rw [Finset.sum_mul]
  rw [avg_sum (s:=bank k a c v w) (F:=fare k h c v w)
    (fun _ _ => (hq.bill_band ..).ratio _),avg_sum (s:=bank k a c v w) (F:=fun j t =>
      placeWeight a b (label c v w j) t * (t-(pane k h v w).C))
      (fun _ _ => place_band ..),sum_div]
  refine sum_congr rfl fun j hj => ?_
  unfold fare
  rw [avg_div,Pane.transformed _ ha (bank_pos hj)]

lemma place_nn (hz : 0 < z) (a b t : ℝ) : 0 ≤ placeWeight a b z t := by
  unfold placeWeight
  rcases chi_cases (Set.Ioo (z*a) (z*b)) t with h|h <;> rw [h] <;> positivity

lemma place_inside {t : ℝ} (h : t ∈ Set.Ioo (z*a) (z*b)) :
    placeWeight a b z t = 1/z := by rw [placeWeight,chi_pos h,mul_one]
lemma place_outside {t : ℝ} (h : t ∉ Set.Ioo (z*a) (z*b)) :
    placeWeight a b z t = 0 := by rw [placeWeight,chi_out h,mul_zero]
lemma pulse_nn (k a b t : ℝ) (c : ℕ → ℝ) (v w : ℕ) :
    0 ≤ pulse k a b c v w t := sum_nonneg fun _ hj => place_nn (bank_pos hj) ..

end Runner
