import Orbit.ClipArea

noncomputable section
open Finset
namespace Runner

def pace (k h : ℝ) (v : ℕ) := cap h v / k
def flow (k h : ℝ) (S : Finset ℕ) := ∑ v ∈ S, pace k h v
def loadPair (k h : ℝ) (v w : ℕ) := pace k h v * pace k h w / 2
def levy (k h : ℝ) (v w : ℕ) := if v = w then 1 else (pane k h v w).tax
def paid (k h : ℝ) (v w : ℕ) := loadPair k h v w * levy k h v w
def blockTax (k h : ℝ) (S : Finset ℕ) := ∑ v ∈ S, ∑ w ∈ S, paid k h v w
def selfTax (k h : ℝ) (S : Finset ℕ) := ∑ v ∈ S, loadPair k h v v

variable {k h y x : ℝ} {v w : ℕ} {S U : Finset ℕ}

lemma pace_pos (hk : 0 < k) (hh : 0 < h) (hv : 0 < v) : 0 < pace k h v :=
  div_pos (cap_pos hh hv) hk
lemma pace_nn (hk : 0 < k) (hh : 0 < h) (v : ℕ) : 0 ≤ pace k h v := by
  unfold pace cap;positivity

lemma flow_nn (hk : 0 < k) (hh : 0 < h) (S : Finset ℕ) : 0 ≤ flow k h S :=
  sum_nonneg fun _ _ => pace_nn hk hh _

lemma flow_mono (hk : 0 < k) (hh : 0 < h) (hs : U ⊆ S) : flow k h U ≤ flow k h S :=
  sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => pace_nn hk hh _

lemma flow_cont (k : ℝ) (S : Finset ℕ) : Continuous (fun h => flow k h S) := by
  unfold flow pace cap;fun_prop

lemma flow_target (k : ℝ) (hS : PosSet S) (hx : 0 < x) (hu : x ≤ S.card / k) :
    ∃ h : ℝ, 0 < h ∧ flow k h S = x := by
  have hl : flow k 0 S = 0 := by simp [flow,pace,cap]
  have hr : flow k 1 S = S.card / k := by
    unfold flow pace cap
    rw [← sum_div]
    have h : ∀ v ∈ S, min 1 ((1:ℝ)*v) = 1 := fun v hv => by
      rw [one_mul];exact min_eq_left (by exact_mod_cast hS v hv)
    rw [sum_congr rfl h]
    simp
  obtain ⟨h,hh,he⟩ := intermediate_value_Icc zero_le_one (flow_cont k S).continuousOn
    (show x ∈ Set.Icc (flow k 0 S) (flow k 1 S) from ⟨hl.trans_le hx.le,hu.trans_eq hr.symm⟩)
  refine ⟨h,lt_of_le_of_ne hh.1 ?_,he⟩
  intro e
  subst h
  exact hx.ne (hl.symm.trans he)

lemma load_formula (k h : ℝ) (v w : ℕ) :
    loadPair k h v w = cap h v * cap h w / (2*k^2) := by unfold loadPair pace;ring

lemma load_nn (hk : 0 < k) (hh : 0 < h) (v w : ℕ) : 0 ≤ loadPair k h v w :=
  div_nonneg (mul_nonneg (pace_nn hk hh v) (pace_nn hk hh w)) (by norm_num)
lemma levy_nn (hk : 0 < k) (hh : 0 < h) (hv : 0 < v) (hw : 0 < w) :
    0 ≤ levy k h v w := by
  unfold levy;split
  · exact zero_le_one
  exact (pane_proper hk hh hv hw).tax_nn

lemma levy_swap (k h : ℝ) (v w : ℕ) : levy k h v w = levy k h w v := by
  simp only [levy,eq_comm (a:=v) (b:=w),pane_swap k h w v]

lemma paid_nn (hk : 0 < k) (hh : 0 < h) (hv : 0 < v) (hw : 0 < w) :
    0 ≤ paid k h v w := mul_nonneg (load_nn hk hh _ _) (levy_nn hk hh hv hw)

@[simp] lemma paid_self (k h : ℝ) (v : ℕ) : paid k h v v = loadPair k h v v := by
  simp [paid,levy]
lemma load_row (k h : ℝ) (S : Finset ℕ) (v : ℕ) :
    ∑ w ∈ S, loadPair k h v w = pace k h v * flow k h S / 2 := by
  simp only [loadPair,flow,← sum_div,← mul_sum]
lemma load_total (k h : ℝ) (S : Finset ℕ) :
    ∑ v ∈ S, ∑ w ∈ S, loadPair k h v w = flow k h S ^ 2 /2 := by
  simp only [load_row,← sum_div,← sum_mul,sq]
  rfl

structure Midway (k h : ℝ) (S : Finset ℕ) : Prop where
  many : 2 ≤ k
  width : 0 < h
  pos : PosSet S
  num : (S.card:ℝ) = k
  total : flow k h S = 1/2

lemma midway_exists (hk : 2 ≤ k) (hs : PosSet S) (hn : (S.card:ℝ) = k) :
    ∃ h, Midway k h S := by
  have hu : 1/2 ≤ (S.card:ℝ)/k := by rw [hn,div_self (by linarith)];norm_num
  obtain ⟨h,hh,he⟩ := flow_target k hs (by norm_num) hu
  exact ⟨h,hk,hh,hs,hn,he⟩

lemma Midway.kpos (M : Midway k h S) : 0 < k := by linarith [M.many]

lemma Midway.self_le (M : Midway k h S) : selfTax k h S ≤ blockTax k h S := by
  refine sum_le_sum fun v hv => ?_
  rw [← paid_self]
  exact single_le_sum (f:=paid k h v)
    (fun w hw => paid_nn M.kpos M.width (M.pos v hv) (M.pos w hw)) hv

lemma Midway.diagonal (M : Midway k h S) : 1/(8*k) ≤ selfTax k h S := by
  have g := sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (pace k h)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,M.num] at g
  rw [← flow,M.total] at g
  have h0 : 0 < k := M.kpos
  unfold selfTax loadPair
  simp_rw [← sq]
  rw [← sum_div]
  field_simp
  linarith

lemma Midway.cores (M : Midway k h S) (hy : 0 < y) (c : ℕ → ℝ) :
    y-1/2 ≤ y*(1-area (Runner.cores k h S c y)) := by
  have hk := M.kpos
  have h0 := blanket_upper S c (fun v hv => inner_nn hk (M.pos v hv) hy h)
  have h1 : ∑ v ∈ S, v*(2*inner k h v y) = ∑ v ∈ S, (1/k-pace k h v)/y := by
    apply sum_congr rfl
    intro v hv
    have := M.pos v hv
    unfold pace inner reach rad
    field_simp
  rw [h1,← sum_div,sum_sub_distrib,← flow,M.total,sum_const,nsmul_eq_mul,M.num,
    mul_one_div,div_self hk.ne'] at h0
  have h2 := (le_div_iff₀ hy).mp h0
  unfold Runner.cores
  linarith

end Runner
