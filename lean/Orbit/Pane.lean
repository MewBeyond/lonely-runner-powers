import Orbit.Handoff
import Orbit.EdgeBasics

noncomputable section
open Finset
namespace Runner

/-- A linear density on a compact interval, with its intercept. -/
structure Pane where
  A : ℝ
  F : ℝ
  C : ℝ

namespace Pane
variable {W : Pane}
structure Proper (W : Pane) : Prop where
  nn : 0 ≤ W.C
  flo : W.C ≤ W.F
  top : W.F < W.A

def len (W : Pane) := W.A-W.F
def energy (W : Pane) := W.len * (W.A+W.F-2*W.C)/2

lemma Proper.lower (h : W.Proper) : 0 ≤ W.F := h.nn.trans h.flo
lemma Proper.upper (h : W.Proper) : 0 < W.A := h.lower.trans_lt h.top
lemma Proper.width (h : W.Proper) : 0 < W.len := sub_pos.mpr h.top
lemma Proper.en (h : W.Proper) : 0 < W.energy :=
  div_pos (mul_pos h.width (by linarith [h.top,h.flo])) (by norm_num)

end Pane

def peak (k : ℝ) (v w : ℕ) := (co v w+co w v)/(2*k)
def part (h : ℝ) (v w : ℕ) := co v w * cap h w
def pane (k h : ℝ) (v w : ℕ) : Pane :=
  ⟨peak k v w, peak k v w - min (part h v w) (part h w v)/k,
    peak k v w - (part h v w + part h w v)/(2*k)⟩

variable {k h z x y : ℝ} {v w : ℕ}

lemma co_div (v w : ℕ) : co v w * (v.gcd w:ℝ) = v := by
  unfold co;exact_mod_cast red_mul ..
lemma co_div' (v w : ℕ) : co w v * (v.gcd w:ℝ) = w := by rw [Nat.gcd_comm,co_div]
lemma co_cross (v w : ℕ) : co v w * (w:ℝ) = co w v * (v:ℝ) := by
  unfold co;exact_mod_cast red_cross ..
lemma co_ne (hv : 0 < v) (vw : v ≠ w) : co v w ≠ co w v := by
  intro he
  have g := co_cross v w
  rw [← he] at g
  apply vw
  exact_mod_cast (mul_left_cancel₀ (co_pos hv w).ne' g).symm

lemma part_pos (hh : 0 < h) (hv : 0 < v) (hw : 0 < w) :
    0 < part h v w := mul_pos (co_pos hv w) (cap_pos hh hw)
lemma part_le (hv : 0 < v) (h : ℝ) (w : ℕ) :
    part h v w ≤ co v w := mul_le_of_le_one_right (co_pos hv w).le (cap_le ..)
lemma part_unsat {w : ℕ} (ht : cap h v < 1) : part h v w ≤ part h w v := by
  rw [part,part,cap_eq h v ht]
  refine (mul_le_mul_of_nonneg_left (cap_le' h w) (by unfold co; positivity)).trans ?_
  exact le_of_eq (by linarith [congrArg (fun x => x*h) (co_cross v w)])

lemma pane_swap (k h : ℝ) (v w : ℕ) : pane k h w v = pane k h v w := by
  unfold pane peak
  rw [add_comm (co w v),min_comm,add_comm (part h w v)]

lemma pane_len (k h : ℝ) (v w : ℕ) :
    (pane k h v w).len = min (part h v w) (part h w v)/k := by
  simp only [Pane.len,pane,sub_sub_cancel]
lemma len_unsat {w : ℕ} (ht : cap h v < 1) (k : ℝ) :
    (pane k h v w).len = co v w * cap h w / k := by
  rw [pane_len,min_eq_left (part_unsat ht)]; rfl

lemma pane_proper (hk : 0 < k) (hh : 0 < h) (hv : 0 < v) (hw : 0 < w) :
    (pane k h v w).Proper := by
  have a := part_pos hh hv hw
  have b := part_pos hh hw hv
  constructor
  · exact sub_nonneg.mpr (div_le_div_of_nonneg_right
      (add_le_add (part_le hv h w) (part_le hw h v)) (by positivity))
  · refine sub_le_sub_left ?_ _
    rw [div_le_div_iff₀ hk (by positivity)]
    nlinarith [min_le_left (part h v w) (part h w v),min_le_right (part h v w) (part h w v)]
  exact sub_lt_self _ (div_pos (lt_min a b) hk)

lemma pane_energy (hk : 0 < k) (h : ℝ) (v w : ℕ) :
    (pane k h v w).energy = co v w*co w v * (cap h v * cap h w / (2*k^2)) := by
  have eq : (pane k h v w).A + (pane k h v w).F - 2*(pane k h v w).C =
      max (part h v w) (part h w v) / k := by
    simp only [pane]
    field_simp
    linarith [min_add_max (part h v w) (part h w v)]
  rw [Pane.energy,pane_len,eq,div_mul_div_comm,min_mul_max,part,part]
  ring

lemma pane_floor (hk : 0 < k)
    (hf : (pane k h v w).C ≤ z) (hl : peak k v w - co v w/k ≤ z)
    (hr : peak k v w - co w v/k ≤ z) :
    (pane k h v w).F ≤ z := by
  change peak k v w - (part h v w+part h w v)/(2*k) ≤ z at hf
  change peak k v w - min (part h v w) (part h w v)/k ≤ z
  have ha : peak k v w - part h v w / k ≤ z := by
    rcases (cap_le h w).eq_or_lt with e|e
    · rwa [part,e,mul_one]
    have hp : part h w v ≤ part h v w := part_unsat e
    exact le_trans (sub_le_sub_left (by
      rw [div_le_div_iff₀ (by positivity) hk]; nlinarith : (part h v w + part h w v) / (2*k) ≤
        part h v w / k) _) hf
  have hb : peak k v w - part h w v / k ≤ z := by
    rcases (cap_le h v).eq_or_lt with e|e
    · rwa [part,e,mul_one]
    have hp : part h v w ≤ part h w v := part_unsat e
    exact le_trans (sub_le_sub_left (by
      rw [div_le_div_iff₀ (by positivity) hk]; nlinarith : (part h v w + part h w v) / (2*k) ≤
        part h w v / k) _) hf
  rcases le_total (part h v w) (part h w v) with h|h
  · rwa [min_eq_left h]
  rwa [min_eq_right h]

lemma pane_min (hk : 0 < k) (hv : 0 < v) (hw : 0 < w) (h : ℝ) :
    |co v w - co w v| / (2*k) ≤ (pane k h v w).F := by
  simp only [pane,peak]
  have ha := (min_le_left _ (part h w v)).trans (part_le hv h w)
  have hb := (min_le_right (part h v w) _).trans (part_le hw h v)
  field_simp
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma floor_pos (hk : 0 < k) (hv : 0 < v) (hw : 0 < w) (hne : v ≠ w) (h : ℝ) :
    0 < (pane k h v w).F :=
  lt_of_lt_of_le (div_pos (abs_pos.mpr (sub_ne_zero.mpr (co_ne hv hne))) (by positivity))
    (pane_min hk hv hw h)

end Runner
