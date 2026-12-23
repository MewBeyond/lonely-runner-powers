import Orbit.PeriodicMean

noncomputable section
open Finset
namespace Runner
namespace Trio

variable {a b v w : ℕ} {u y s r x t : ℝ}

def residual (a : ℕ) (u x : ℝ) := round (a*x-u)

lemma gap_error (g : wrap (a*x-u) ≤ r) (h : wrap (a*t-u) ≤ r) :
    |a*(x-t)-((residual a u x:ℝ)-residual a u t)| ≤ 2*r := by
  have h1 : a*(x-t)-((residual a u x:ℝ)-residual a u t) =
      (a*x-u-↑(residual a u x)) - (a*t-u-↑(residual a u t)) := by ring
  rw [h1,two_mul]
  exact (abs_sub ..).trans (add_le_add g h)

lemma common_label (hh : 2*r*(a+b:ℝ) < 1)
    (g : wrap (a*x-u) ≤ r) (h : wrap (a*t-u) ≤ r)
    (g' : wrap (b*x-y) ≤ r) (h' : wrap (b*t-y) ≤ r) :
    b*(residual a u x-residual a u t:ℤ) = a*(residual b y x-residual b y t:ℤ) := by
  have ht : |(b*(residual a u x-residual a u t:ℤ) -
      a*(residual b y x-residual b y t:ℤ):ℤ)| < 1 := by
    have h1 := abs_le.mp (gap_error g h)
    have h2 := abs_le.mp (gap_error g' h')
    have hb := Nat.cast_nonneg (α:=ℝ) b
    have ha := Nat.cast_nonneg (α:=ℝ) a
    apply (Int.cast_lt (R:=ℝ)).mp
    push_cast
    rw [abs_lt]
    constructor <;> linarith only [mul_le_mul_of_nonneg_left h1.1 hb,
      mul_le_mul_of_nonneg_left h1.2 hb,mul_le_mul_of_nonneg_left h2.1 ha,
      mul_le_mul_of_nonneg_left h2.2 ha,hh]
  rw [abs_lt] at ht
  omega

lemma pulse_circle (ha : 0 < a) (hc : a.Coprime b)
    (hh : 2*r*(a+b:ℝ) < 1)
    (g : wrap (a*x-u) ≤ r) (h : wrap (a*t-u) ≤ r)
    (g' : wrap (b*x-y) ≤ r) (h' : wrap (b*t-y) ≤ r) :
    x ∈ arc ((u+residual a u t)/a-r/a) ((u+residual a u t)/a+r/a) := by
  obtain ⟨j,hj⟩ := hc.isCoprime.dvd_of_dvd_mul_left
    (show (a:ℤ) ∣ b*(residual a u x-residual a u t:ℤ) from
      ⟨_,common_label hh g h g' h'⟩)
  have hu := congrArg (Int.cast (R:=ℝ)) hj
  push_cast at hu
  have e : |a*x-u-(residual a u x:ℝ)| ≤ r := g
  rw [abs_le] at e
  refine ⟨j,?_⟩
  rw [← sub_div,← add_div]
  have hp : (0:ℝ) < a := Nat.cast_pos.mpr ha
  rw [div_le_iff₀ hp,le_div_iff₀ hp]
  constructor <;> linarith only [hu,e.1,e.2]

lemma pair_one_side (ha : 0 < a) (hc : a.Coprime b)
    (hh : 2*r*(a+b:ℝ) < 1) (hr : 0 < r) (u y : ℝ) :
    correlate (pulseAt a u r) (pulseAt b y r) ≤ 2*r/a := by
  have h0 := read ((pulse_ok a u r).mul (pulse_ok b y r))
  by_cases h : ∃ t, wrap (a*t-u) ≤ r ∧ wrap (b*t-y) ≤ r
  · obtain ⟨t,ht,ht'⟩ := h
    let c := (u+residual a u t)/a
    have hu := read (Tame.of_chi (arc_meas (c-r/a) (c+r/a)))
    refine le_trans (h0.le hu ?_) ((area_turn (arc_meas ..)).symm.trans_le
      ((arc_ball _ _ (by positivity)).trans_eq (mul_div_assoc ..).symm))
    intro x
    unfold pulseAt
    rw [← bit_and]
    by_cases hx : wrap (a*x-u) ≤ r ∧ wrap (b*x-y) ≤ r
    · rw [bit_on hx,chi_pos (pulse_circle ha hc hh hx.1 ht hx.2 ht')]
    rw [bit_off hx]
    rcases chi_cases (arc (c-r/a) (c+r/a)) x with e|e <;> norm_num [e]
  apply le_trans _ (show 0 ≤ 2*r/a by positivity)
  refine h0.le (Reads.const 0) fun t => ?_
  unfold pulseAt
  rw [← bit_and,bit_off (not_exists.mp h t)]

lemma pair_reduced (hw : 0 < w) (r u y : ℝ) :
    correlate (pulseAt v u r) (pulseAt w y r) =
      correlate (pulseAt (red v w) u r) (pulseAt (red w v) y r) := by
  refine Eq.trans ?_ (mean_clock
    ((pulse_ok _ _ _).mul (pulse_ok _ _ _))
    ((pulse_per _ _ _).mul (pulse_per _ _ _)) (Nat.gcd_pos_of_pos_right v hw))
  apply congrArg mean
  funext t
  have h1 : red v w*((v.gcd w:ℝ)*t) = v*t := by
    rw [← mul_assoc,← Nat.cast_mul,red_mul]
  have h2 : red w v*((v.gcd w:ℝ)*t) = w*t := by
    rw [← mul_assoc,← Nat.cast_mul,red_mul']
  simp only [clock,pulseAt,h1,h2]

lemma close_pair (hv : 0 < v) (hw : 0 < w) (hr : 0 < r)
    (hh : 4*r*(high v w:ℝ) < 1) (u y : ℝ) :
    correlate (pulseAt v u r) (pulseAt w y r) ≤ 2*r/high v w := by
  have ha : 2*r*(red v w+red w v:ℝ) < 1 := by
    have h1 : (red v w:ℝ) ≤ high v w := Nat.cast_le.mpr (le_max_left ..)
    have h2 : (red w v:ℝ) ≤ high v w := Nat.cast_le.mpr (le_max_right ..)
    nlinarith
  rw [pair_reduced hw]
  rcases max_choice (red v w) (red w v) with h|h
  · rw [high,h]
    exact pair_one_side (red_pos hv _) (red_cop hv _) ha hr _ _
  rw [high,h,correlate_symm]
  rw [add_comm] at ha
  exact pair_one_side (red_pos hw _) (red_cop hw _) ha hr _ _

end Trio
end Runner
