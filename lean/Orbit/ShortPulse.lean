import Orbit.Coloring
import Orbit.SmallWindows

noncomputable section
open Finset
namespace Runner

variable {D v w : ℕ} {S : Finset ℕ} {c : ℕ → ℝ}
  {k h Z t e a b : ℝ}

lemma pulse_integral {d : ℝ} (hk : 0 < k) (hh : 0 < h) (hab : a ≤ b)
    (hv : 0 < v) (hw : 0 < w)
    (H : ∀ t ∈ Set.Ioo (pane k h v w).F (pane k h v w).A,
      pulse k a b c v w t ≤ d) :
    avg a b (rate k h a c v w) ≤ d * loadPair k h v w := by
  have hq := pane_proper hk hh hv hw
  rw [harmonic_formula hk hh hab hv hw,div_le_iff₀ (mul_pos (co_pos hv w) (co_pos hw v))]
  have g := avg_mono (profile_band k h a b (pane k h v w).F (pane k h v w).A c v w)
    ((Band.cont (show Continuous fun t => t-(pane k h v w).C by fun_prop) _ _).scale d)
    (fun t ht => mul_le_mul_of_nonneg_right (H t ht) (sub_nonneg.mpr (hq.flo.trans ht.1.le)))
  rw [avg_scale,hq.avg_eq,pane_energy hk,← load_formula] at g
  exact g.trans (le_of_eq (by ring))

lemma pulse_integral_large (hk : 0 < k) (hh : 0 < h) (ha : 0 < a) (hab : a ≤ b)
    (hv : 0 < v) (hw : 0 < w) (c : ℕ → ℝ) :
    avg a b (rate k h a c v w) ≤
      ((b/a-1)+8*b/(pane k h v w).A) * loadPair k h v w := by
  have hb := ha.trans_le hab
  let W := pane k h v w
  have hq : W.Proper := pane_proper hk hh hv hw
  have hu := hq.upper
  rcases le_total (W.A/2) W.F with hl|hl
  · refine pulse_integral hk hh hab hv hw ?_
    intro t ht
    have h : W.A/2 < t := hl.trans_lt ht.1
    have ht' : 0 < t := by linarith
    refine (pulse_basic ha hab ht' ..).trans (add_le_add le_rfl ?_)
    change b/t ≤ 8*b/W.A
    rw [div_le_div_iff₀ ht' hu]
    nlinarith
  have hc : avg W.F W.A (profile k h a b c v w) ≤
      (b/a-1)*W.energy + W.len*b := by
    have hc' := (Band.cont (show Continuous fun t => t-W.C by fun_prop) W.F W.A).scale (b/a-1)
    rw [← hq.avg_eq,← avg_scale,Pane.len,← avg_const hq.top.le,← avg_add hc' (Band.const ..)]
    apply avg_mono (profile_band ..) (hc'.add (Band.const ..))
    intro t ht
    have ht' := hq.lower.trans_lt ht.1
    have g := mul_le_mul_of_nonneg_right (pulse_basic ha hab ht' k c v w)
      (sub_nonneg.mpr (hq.flo.trans ht.1.le))
    change _ ≤ _*(t-W.C) + b
    rw [add_mul] at g
    apply g.trans
    refine add_le_add le_rfl ?_
    rw [div_mul_eq_mul_div,div_le_iff₀ ht']
    nlinarith [hq.nn]
  have hlast : W.len*b ≤ 8*b/W.A * W.energy := by
    have hg : W.A/2 ≤ W.A+W.F-2*W.C := by linarith [hq.flo]
    rw [Pane.energy]
    have hw := hq.width
    field_simp
    linarith [hq.upper]
  rw [harmonic_formula hk hh hab hv hw,div_le_iff₀ (mul_pos (co_pos hv w) (co_pos hw v))]
  apply le_trans (hc.trans (add_le_add le_rfl hlast))
  rw [← add_mul]
  dsimp [W]
  rw [pane_energy hk,← load_formula]
  exact le_of_eq (by ring)

def lowPairs (k Z : ℝ) (S : Finset ℕ) :=
  (S ×ˢ S).filter (fun p => (high p.1 p.2:ℝ) ≤ k*Z)

def Few (k Z e : ℝ) (S : Finset ℕ) := ((lowPairs k Z S).card:ℝ) ≤ e*k^2

lemma lowPairs_sum (k Z : ℝ) (S : Finset ℕ) :
    (∑ v ∈ S, ∑ w ∈ S, bit ((high v w:ℝ) ≤ k*Z)) = ((lowPairs k Z S).card:ℝ) := by
  rw [lowPairs,← sum_bit,sum_product]

lemma high_peak (hk : 0 < k) (hl : k*Z < high v w) (h : ℝ) :
    Z < 2*(pane k h v w).A := by
  have he : (high v w:ℝ) ≤ co v w+co w v := by
    unfold high co;rw [Nat.cast_max]
    exact max_le (by simp) (by simp)
  simp only [pane,peak]
  field_simp
  linarith

lemma Lattice.pulse_integral (hc : Lattice D S c) (hd : 0 < D) (hS : PosSet S)
    (hv : v ∈ S) (hw : w ∈ S) (hk : 0 < k) (hh : 0 < h)
    (ha : 0 < a) (hab : a ≤ b) (hZ : 0 < Z) :
    avg a b (rate k h a c v w) ≤ (b/a-1+16*b/Z)*loadPair k h v w +
      D/(2*k^2) * bit ((high v w:ℝ) ≤ k*Z) := by
  have hb := ha.trans_le hab
  have hv' := hS v hv
  have hw' := hS w hw
  have hw0 := load_nn hk hh v w
  rcases le_or_gt (high v w:ℝ) (k*Z) with g|g
  · rw [bit_on g,mul_one]
    refine (Runner.pulse_integral hk hh hab hv' hw' (d:=b/a-1+D) (fun t ht =>
      hc.pulse_le hd hv hw ha hab ((pane_proper hk hh hv' hw').lower.trans_lt ht.1) k)).trans ?_
    have hg : loadPair k h v w ≤ 1/(2*k^2) := by
      rw [load_formula]
      exact div_le_div_of_nonneg_right (mul_le_one₀ (cap_le ..)
        (cap_pos hh hw').le (cap_le ..)) (by positivity)
    rw [add_mul,add_mul]
    refine add_le_add (le_add_of_nonneg_right (mul_nonneg (by positivity) hw0)) ?_
    exact (mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg D)).trans (le_of_eq (by ring))
  rw [bit_off g.not_ge,mul_zero,add_zero]
  refine (pulse_integral_large hk hh ha hab hv' hw' c).trans
    (mul_le_mul_of_nonneg_right (add_le_add le_rfl ?_) hw0)
  rw [div_le_div_iff₀ (pane_proper hk hh hv' hw').upper hZ]
  nlinarith [high_peak hk g h]
end Runner
