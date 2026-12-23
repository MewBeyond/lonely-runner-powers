import Orbit.Flexible

noncomputable section
open Finset
namespace Runner

variable {k h : ℝ} {v w : ℕ} {S : Finset ℕ}

lemma Pane.Proper.solid {W : Pane} (hw : W.Proper) (hz : W.C = 0)
    (hb : 3*W.F ≤ W.A) : 5/32 ≤ W.tax := by
  by_contra! h
  have hl := hw.left_lt (h.trans (by norm_num))
  have hu : W.A ≤ 3/2 := le_of_not_gt fun ha =>
    (h.trans_le (by norm_num)).not_ge (hw.large ha.le)
  have hf : W.F ≤ 1/2 := by linarith
  have he : W.lo = 1/2 := by rw [lo,max_eq_right hf,min_eq_right hl.le]
  have h1 : W.hi ≤ 1 := (min_le_right ..).trans (max_le (by linarith) le_rfl)
  have h2 := hw.bounds.2.2
  have h3 := hw.lower.trans (hw.bounds.1.trans hw.bounds.2.1)
  have h4 := hw.ends_half hu
  rw [he,energy,len,hz] at h4
  have h5 := mul_lt_mul_of_pos_right h hw.en
  rw [energy,len,hz] at h5
  have hf' : 9*W.F^2 ≤ W.A^2 := by nlinarith [hw.lower]
  nlinarith only [h4,h5,hf',pow_le_pow_left₀ h3 h1 2,pow_le_pow_left₀ h3 h2 2]

lemma co_double (hv : 0 < v) (h : v ≤ 2*w) : co v w ≤ 2*co w v := by
  apply le_of_mul_le_mul_right _ (Nat.cast_pos (α:=ℝ) |>.mpr (Nat.gcd_pos_of_pos_left w hv))
  rw [co_div,mul_assoc,co_div']
  exact_mod_cast h

lemma solid_ratio (hk : 0 < k) (hv : 0 < v) (hw : 0 < w) (r : v ≤ 2*w) (s : w ≤ 2*v)
    (hv' : cap h v = 1) (hw' : cap h w = 1) :
    3*(pane k h v w).F ≤ (pane k h v w).A := by
  simp only [pane,part,hv',hw',mul_one,peak]
  field_simp
  rcases le_total (co v w) (co w v) with g|g
  · rw [min_eq_left g];linarith [co_double hw s]
  rw [min_eq_right g];linarith [co_double hv r]

lemma solid_C (hv' : cap h v = 1) (hw' : cap h w = 1) (k : ℝ) :
    (pane k h v w).C = 0 := by simp [pane,peak,part,hv',hw']

lemma solid_pair (hk : 0 < k) (hh : 0 < h) (hv : 0 < v) (hw : 0 < w)
    (hv' : cap h v = 1) (hw' : cap h w = 1)
    (g : (v ≤ 2*w ∧ w ≤ 2*v) ∨ 3/2 ≤ peak k v w) :
    1 ≤ 64/5 * k^2 * paid k h v w := by
  have hl : 5/32 ≤ levy k h v w := by
    rw [levy]
    split
    · norm_num
    rcases g with hr|hr
    · exact (pane_proper hk hh hv hw).solid (solid_C hv' hw' k)
        (solid_ratio hk hv hw hr.1 hr.2 hv' hw')
    exact le_trans (by norm_num : (5:ℝ)/32 ≤ 1/6) ((pane_proper hk hh hv hw).large hr)
  rw [paid,load_formula,hv',hw']
  field_simp
  linarith

def lifted (h : ℝ) (S : Finset ℕ) := S.filter (fun v => 1/2 < cap h v ∧ cap h v < 1)
def solid (h : ℝ) (S : Finset ℕ) := S.filter (fun v => cap h v = 1)
def bump (k h : ℝ) (S : Finset ℕ) := ∑ v ∈ lifted h S, (cap h v-1/2)/k
def plateau (k h : ℝ) (S : Finset ℕ) := ((solid h S).card:ℝ)/k

lemma bump_nn (hk : 0 < k) (h : ℝ) (S : Finset ℕ) : 0 ≤ bump k h S :=
  sum_nonneg fun _ hv => div_nonneg (sub_nonneg.mpr (mem_filter.mp hv).2.1.le) hk.le

lemma Midway.bump_bound (M : Midway k h S) :
    (bump k h S)^2 ≤ 3*blockTax k h (lifted h S) := by
  rw [bump,sq,sum_mul,blockTax,mul_sum]
  refine sum_le_sum fun v hv => ?_
  obtain ⟨h1,l1,r1⟩ := mem_filter.mp hv
  rw [mul_sum,mul_sum]
  refine sum_le_sum fun w hw => ?_
  obtain ⟨h2,l2,r2⟩ := mem_filter.mp hw
  exact score_pair M.kpos M.width (M.pos v h1) (M.pos w h2) l1.le l2.le r1 r2

end Runner
