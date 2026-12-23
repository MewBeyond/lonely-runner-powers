import Orbit.Pane

/-! The label is the directed distance between lifts of two centers,
scaled by the least common multiple of their speeds. The phases are
real until a lattice denominator is explicitly introduced. -/

noncomputable section
open Finset
namespace Runner

def pitch (v w : ℕ) := v * red w v
def twist (c : ℕ → ℝ) (v w : ℕ) := co v w*c w - co w v*c v
def gapId (v w : ℕ) (n m : ℤ) := (red v w:ℤ)*m - (red w v:ℤ)*n
def label (c : ℕ → ℝ) (v w : ℕ) (j : ℤ) := (j:ℝ)+twist c v w

variable {k h z x y : ℝ} {v w : ℕ} {n m : ℤ} {c : ℕ → ℝ}

lemma pitch_swap (v w : ℕ) : pitch w v = pitch v w := by
  unfold pitch;rw [mul_comm,mul_comm v,red_cross]
lemma pitch_pos (hv : 0 < v) (hw : 0 < w) : 0 < pitch v w := mul_pos hv (red_pos hw v)
lemma pitch_eq (v w : ℕ) : (pitch v w:ℝ) = (v:ℝ) * co w v := by
  simp only [pitch,Nat.cast_mul,co]
lemma pitch_eq' (v w : ℕ) : (pitch v w:ℝ) = co v w * co w v * (v.gcd w:ℝ) := by
  rw [pitch_eq,mul_right_comm _ (co w v),co_div]
lemma pitch_node (hv : 0 < v) (w : ℕ) (n : ℤ) (c : ℕ → ℝ) :
    (pitch v w:ℝ) * node c v n = co w v * ((n:ℝ)+c v) := by
  rw [pitch_eq,node];field_simp
lemma gap_eq (hv : 0 < v) (hw : 0 < w) (n m : ℤ) (c : ℕ → ℝ) :
    (pitch v w:ℝ)*(node c w m-node c v n) = label c v w (gapId v w n m) := by
  rw [mul_sub,pitch_node hv,← pitch_swap,pitch_node hw]
  simp only [label,gapId,Int.cast_sub,Int.cast_mul,Int.cast_natCast,twist,co]
  ring

lemma pitch_rad (hv : 0 < v) (w : ℕ) (k : ℝ) :
    (pitch v w:ℝ)*rad k v = co w v/(2*k) := by
  rw [pitch_eq,rad,mul_div_assoc',mul_one,← div_div,div_right_comm,
    mul_div_cancel_left₀ _ (Nat.cast_pos.mpr hv).ne']

lemma pitch_reach (hy : 0 < y) (hv : 0 < v) (w : ℕ) (k : ℝ) :
    (pitch v w:ℝ)*y*reach k v y = co w v/(2*k) := by
  rw [reach,mul_assoc,mul_div_cancel₀ _ hy.ne',pitch_rad hv]

lemma pitch_inner (hy : 0 < y) (hv : 0 < v) (w : ℕ) (k h : ℝ) :
    (pitch v w:ℝ)*y*inner k h v y = (co w v-part h w v)/(2*k) := by
  rw [inner,← mul_assoc,pitch_reach hy hv,part]
  ring

lemma span_core (hv : 0 < v) (hw : 0 < w) (hy : 0 < y)
    (n m : ℤ) (c : ℕ → ℝ) (h : ℝ) :
    (pitch v w:ℝ)*y*(node c w m - inner k h w y - (node c v n + inner k h v y)) =
      label c v w (gapId v w n m) * y - (pane k h v w).C := by
  have hl := pitch_inner hy hv w k h
  have hr := pitch_inner hy hw v k h
  rw [pitch_swap] at hr
  simp only [pane,peak]
  rw [← gap_eq hv hw]
  linear_combination -hl -hr

lemma gap_restrict (hk : 0 < k) (hv : 0 < v) (hw : 0 < w) (hy : 0 < y)
    (ht : StepAt k h c v w n m y x) :
    label c v w (gapId v w n m) * y ∈ Set.Icc (pane k h v w).F (pane k h v w).A := by
  obtain ⟨s,t,u,l,r⟩ := ht
  have h1 : 0 < (pitch v w:ℝ)*y := mul_pos (by exact_mod_cast pitch_pos hv hw) hy
  have hh := mul_nonneg h1.le (sub_nonneg.mpr (l.trans r))
  rw [span_core hv hw hy] at hh
  have hl := pitch_reach hy hv w k
  have hr := pitch_reach hy hw v k
  rw [pitch_swap] at hr
  have he := congrArg (fun z => z*y) (gap_eq hv hw n m c)
  have hs := (mul_lt_mul_of_pos_left s h1).le
  have ht := (mul_lt_mul_of_pos_left t h1).le
  have hu := mul_le_mul_of_nonneg_left u h1.le
  constructor
  · apply pane_floor hk (sub_nonneg.mp hh)
    · unfold peak
      linear_combination ht - hl + hr + he
    unfold peak
    linear_combination hs + hl - hr + he
  change _ ≤ peak k v w
  unfold peak
  linear_combination hu + hl + hr - he

lemma gap_shift (v w : ℕ) (n m i : ℤ) :
    gapId v w (n+v*i) (m+w*i) = gapId v w n m := by
  have h : (red v w:ℤ) * w = (red w v:ℤ) * v := by exact_mod_cast red_cross v w
  unfold gapId
  linear_combination i*h

lemma step_back (hv : 0 < v) (hw : 0 < w) (i : ℤ)
    (ht : StepAt k h c v w (n+v*i) m y x) :
    StepAt k h c v w n (m-w*i) y (x-i) := by
  have e : node c w (m-w*i) = node c w m - i := by
    simpa only [mul_neg,Int.cast_neg,sub_eq_add_neg] using node_shift hw c m (-i)
  unfold StepAt at *
  rw [e]
  rw [node_shift hv] at ht
  obtain ⟨_,_,_,_,_⟩ := ht
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith

end Runner
