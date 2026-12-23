import Orbit.Allowance

noncomputable section
open Finset
namespace Runner

def harmony (X Y : ℝ) := 2*X*Y/(X+Y)
def scoreJ (X Y : ℝ) := 1-1/(2*harmony X Y)

variable {k h X Y : ℝ} {v w : ℕ}

lemma harmonic_pos (hx : 0 < X) (hy : 0 < Y) : 0 < harmony X Y := by
  unfold harmony;positivity

lemma harmonic_ge (hx : 1/2 ≤ X) (hy : 1/2 ≤ Y) : 1/2 ≤ harmony X Y := by
  rw [harmony,le_div_iff₀ (by linarith)]
  nlinarith

lemma harmonic_le {u : ℝ} (hx : 0 < X) (hy : 0 < Y) (hx' : X ≤ u) (hy' : Y ≤ u) :
    harmony X Y ≤ u := by
  rw [harmony,div_le_iff₀ (by linarith)]
  nlinarith

lemma score_range (lx : 1/2 ≤ X) (ly : 1/2 ≤ Y) (ux : X ≤ 1) (uy : Y ≤ 1) :
    0 ≤ scoreJ X Y ∧ scoreJ X Y ≤ 1/2 := by
  have hl := harmonic_ge lx ly
  have hu := harmonic_le (by linarith) (by linarith) ux uy
  have hp : 0 < 2*harmony X Y := by linarith
  unfold scoreJ
  constructor
  · rw [sub_nonneg,div_le_iff₀ hp];linarith
  rw [sub_le_comm,le_div_iff₀ hp];linarith

lemma score_dom (hx : 0 < X) (hy : 0 < Y) :
    (X-1/2)*(Y-1/2) ≤ X*Y*(scoreJ X Y)^2 := by
  unfold scoreJ harmony
  field_simp
  nlinarith only [sq_nonneg (X-Y)]

lemma Pane.Proper.capture {W : Pane} {s : ℝ} (hw : W.Proper) (hs : 0 < s)
    (h : W.len = W.A*s) (hl : 0 ≤ 1-1/(2*s)) (ht : W.tax < 1) :
    1-1/(2*s) ≤ W.lowerFrac + W.upperFrac := by
  have ha := hw.left_lt ht
  have h1 : 1/2 ≤ W.lo := le_min ha.le (le_max_right ..)
  have h2 : 1-1/W.A ≤ W.upperFrac := (le_max_left ..).trans hw.upper_lowerBound
  have h3 : 0 ≤ W.upperFrac * (1-1/(2*s)) := mul_nonneg hw.high_nn hl
  have h4 : 1-W.lowerFrac ≤ 1/(2*s) * (1+(1-1/W.A)) := by
    have hu := hw.upper
    have ht := hw.width
    rw [lowerFrac,one_sub_div ht.ne']
    change (W.len-(W.lo-W.F))/W.len ≤ _
    have eq : W.len-(W.lo-W.F) = W.A-W.lo := by rw [len];ring
    rw [eq,h]
    field_simp
    linarith
  linarith only [h3,h4,mul_le_mul_of_nonneg_left h2
    (by positivity : 0 ≤ 1/(2*s))]

lemma Pane.Proper.score {W : Pane} {s : ℝ} (hw : W.Proper) (hs : 0 < s)
    (h : W.len = W.A*s) (hl : 0 ≤ 1-1/(2*s)) (hu : 1-1/(2*s) ≤ 1/2) :
    2/3*(1-1/(2*s))^2 ≤ W.tax := by
  rcases le_total (1/6) W.tax with ht|ht
  · nlinarith
  have g := hw.capture hs h hl (ht.trans_lt (by norm_num))
  rcases lt_or_ge W.A (3/2) with ha|ha
  · have h1 := mul_le_mul_of_nonneg_left g hl
    have h2 := mul_le_mul_of_nonneg_right hu hw.high_nn
    nlinarith only [h1,h2,hw.frac_half ha.le,
      sq_nonneg (W.lowerFrac - (1-1/(2*s))/2),sq_nonneg (1-1/(2*s))]
  nlinarith [hw.large ha]

lemma pair_ratio (hv : cap h v < 1) (hw : cap h w < 1) :
    co v w * cap h w = co w v * cap h v :=
  (part_unsat hv).antisymm (part_unsat hw)

lemma harmonic_len (hh : 0 < h) (hv : 0 < v) (hw : 0 < w)
    (h1 : cap h v < 1) (h2 : cap h w < 1) (k : ℝ) :
    (pane k h v w).len = (pane k h v w).A * harmony (cap h v) (cap h w) := by
  have he := pair_ratio h1 h2
  have hx := cap_pos hh hv
  have hy := cap_pos hh hw
  rw [len_unsat h1]
  simp only [harmony,pane,peak]
  have hz : 0 < cap h v+cap h w := by positivity
  by_cases hk : k = 0
  · simp [hk]
  field_simp
  linear_combination he

lemma score_pair (hk : 0 < k) (hh : 0 < h) (hv : 0 < v) (hw : 0 < w)
    (l1 : 1/2 ≤ cap h v) (l2 : 1/2 ≤ cap h w) (h1 : cap h v < 1) (h2 : cap h w < 1) :
    ((cap h v-1/2)/k)*((cap h w-1/2)/k) ≤ 3*paid k h v w := by
  have hx := cap_pos hh hv
  have hy := cap_pos hh hw
  obtain ⟨a,b⟩ := score_range l1 l2 h1.le h2.le
  have hq : 2/3*(scoreJ (cap h v) (cap h w))^2 ≤ levy k h v w := by
    rw [levy]
    split
    · nlinarith
    exact (pane_proper hk hh hv hw).score (harmonic_pos hx hy)
      (harmonic_len hh hv hw h1 h2 k) a b
  rw [paid,load_formula]
  field_simp
  nlinarith only [score_dom hx hy,mul_le_mul_of_nonneg_left hq (mul_pos hx hy).le]
end Runner
