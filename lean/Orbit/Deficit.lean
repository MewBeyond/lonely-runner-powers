import Orbit.Halfway

noncomputable section
open Finset
namespace Runner

variable {k h a b e : ℝ} {v w : ℕ} {S : Finset ℕ}

lemma rate_upper (hk : 0 < k) (hh : 0 < h) (hv : 0 < v) (hw : 0 < w) (hne : v ≠ w) :
    avg (1/2) 1 (rate k h (1/2) 0 v w) ≤ loadPair k h v w - paid k h v w := by
  let W := pane k h v w
  have hq := pane_proper hk hh hv hw
  have hg : avg W.F W.A (profile k h (1/2) 1 0 v w) ≤ W.energy - W.tax*W.energy := by
    rw [hq.tax_eq,← hq.avg_eq,← avg_sub (f:=fun t => t-W.C)
      (Band.cont (continuous_id.sub continuous_const) ..) hq.def_band]
    apply avg_mono (profile_band ..)
      ((Band.cont (continuous_id.sub continuous_const) ..).sub hq.def_band)
    intro t ht
    change _ * (t-W.C) ≤ t-W.C-loss t*(t-W.C)
    rw [← one_sub_mul]
    exact mul_le_mul_of_nonneg_right (pulse_loss k v w t)
      (sub_nonneg.mpr (hq.flo.trans ht.1.le))
  rw [harmonic_formula hk hh (by norm_num) hv hw,
    div_le_iff₀ (mul_pos (co_pos hv w) (co_pos hw v)),paid,levy,if_neg hne]
  apply le_trans hg
  dsimp [W]
  rw [pane_energy hk,load_formula]
  exact le_of_eq (by ring)

lemma avg_before (hk : 0 < k) (hh : 0 < h) (hS : PosSet S) (hv : 0 < v)
    (a l u : ℝ) (c : ℕ → ℝ) :
    avg l u (before k h a S c v) = ∑ w ∈ S.erase v, avg l u (rate k h a c v w) :=
  avg_sum (s:=S.erase v) (F:=rate k h a c v)
    fun w hw => rate_band hk hh hv (hS w (mem_erase.mp hw).2) a c l u

lemma avg_totalBefore (hk : 0 < k) (hh : 0 < h) (hS : PosSet S)
    (a l u : ℝ) (c : ℕ → ℝ) :
    avg l u (totalBefore k h a S c) =
      ∑ v ∈ S, ∑ w ∈ S.erase v, avg l u (rate k h a c v w) := by
  unfold totalBefore
  rw [avg_sum (s:=S) (F:=before k h a S c)
    (fun v hv => Band.sum (s:=S.erase v) (F:=rate k h a c v)
      (fun w hw => rate_band hk hh (hS v hv) (hS w (mem_erase.mp hw).2) _ _ _ _))]
  exact sum_congr rfl fun v hv => avg_before hk hh hS (hS v hv) ..

lemma Midway.before (M : Midway k h S) :
    avg (1/2) 1 (totalBefore k h (1/2) S 0) ≤ 1/8 - blockTax k h S := by
  have ht : (∑ v ∈ S, ∑ w ∈ S, loadPair k h v w) = 1/8 := by
    rw [load_total,M.total];norm_num
  rw [avg_totalBefore M.kpos M.width M.pos,← ht,blockTax,← sum_sub_distrib]
  refine sum_le_sum fun v hv => ?_
  rw [← sum_sub_distrib,← add_sum_erase _ _ hv,paid_self,sub_self,zero_add]
  exact sum_le_sum fun w hw => rate_upper M.kpos M.width (M.pos v hv)
    (M.pos w (mem_erase.mp hw).2) (mem_erase.mp hw).1.symm

def margin (k : ℝ) (S : Finset ℕ) (b : ℝ) :=
  b^2 * survival k S 0 (1/b) + 1/8 - (b-1/2)^2/2

lemma Midway.expand (M : Midway k h S) (hb : 1/2 ≤ b) (hu : b ≤ 1)
    {U : ℝ → ℝ} (hU : Band (1/2) 1 U)
    (hc : ∀ y ∈ Set.Ioo (1/2) 1, y*area (pass k h S 0 y) ≤ U y) :
    1/8-avg (1/2) 1 U ≤ margin k S b := by
  have ha : 1/k ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) M.many
  have hg := exposure M.kpos M.pos ha hb
    (Band.cont (continuous_id.sub (continuous_const (y:=(1/2:ℝ)))) ..)
    (hU.shrink le_rfl hu) (h:=h) (c:=0)
    (fun y hy => M.cores (lt_trans (by norm_num) hy.1) 0)
    (fun y hy => hc y ⟨hy.1,hy.2.trans_le hu⟩)
  have hl := avg_widen hU le_rfl hu (fun y hy => le_trans
    (mul_nonneg (by linarith [hy.1]) (area_nn _)) (hc y hy))
  change avg (1/2) b (fun t => t-1/2) ≤ _ at hg
  rw [avg_line hb] at hg
  unfold margin
  linarith

lemma Midway.lower (M : Midway k h S) (hb : 1/2 ≤ b) (hu : b ≤ 1) :
    blockTax k h S ≤ margin k S b := by
  have g := M.expand hb hu (before_band M.kpos M.width M.pos (1/2) _ _ 0)
    (fun y hy => pass_plain M.kpos M.width M.pos (by norm_num) hy.1 0)
  linarith only [g,M.before]

lemma Midway.saving (M : Midway k h S) (hb : 1/2 ≤ b) (hu : b ≤ 1)
    (he : 0 < e) (heu : e ≤ 1/2) :
    avg (1/2) 1 (totalRebate k h e S) ≤ margin k S b - blockTax k h S := by
  have h0 := before_band M.kpos M.width M.pos (1/2) (1/2) 1 0
  have h1 := rebate_band M.kpos M.width M.pos he (1/2) 1
  have g := M.expand hb hu (h0.sub h1)
    (fun y hy => pass_sieved M.kpos M.width M.pos (by norm_num) hy.1 he heu)
  rw [avg_sub h0 h1] at g
  linarith only [g,M.before]

end Runner
