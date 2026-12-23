import Orbit.Groups

noncomputable section
open Finset
namespace Runner

def before (k h a : ℝ) (S : Finset ℕ) (c : ℕ → ℝ) (v : ℕ) (y : ℝ) :=
  ∑ w ∈ S.erase v, rate k h a c v w y

def totalBefore (k h a : ℝ) (S : Finset ℕ) (c : ℕ → ℝ) (y : ℝ) :=
  ∑ v ∈ S, before k h a S c v y

def flexible (h : ℝ) (S : Finset ℕ) := S.filter (fun v => cap h v < 1)

def rebate (k h e : ℝ) (S : Finset ℕ) (v : ℕ) (y : ℝ) :=
  (∑ w ∈ S.erase v, returnOne k h e v w y) - dues k h e v

def totalRebate (k h e : ℝ) (S : Finset ℕ) (y : ℝ) :=
  ∑ v ∈ flexible h S, rebate k h e S v y

variable {k h a b y e : ℝ} {v : ℕ} {S : Finset ℕ}

lemma before_sum (hv : 0 < v) (k h a y : ℝ) (S : Finset ℕ) (c : ℕ → ℝ) :
    ∑ n ∈ range v, ∑ w ∈ S.erase v, priceAt k h a c v w n y = before k h a S c v y := by
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => price_sum hv ..

lemma base_row (hk : 0 < k) (hh : 0 < h) (hv : 0 < v) (hS : PosSet S)
    (ha : 0 < a) (hy : a < y) (c : ℕ → ℝ) :
    y*area (rowPass k h S c v y) ≤ before k h a S c v y := by
  refine le_trans (mul_le_mul_of_nonneg_left (area_biUnion (range v) _) (ha.trans hy).le) ?_
  rw [Finset.mul_sum,← before_sum hv]
  exact sum_le_sum fun _ _ => group_base hk hh hv hS ha hy _ _

lemma cut_row (hk : 0 < k) (hh : 0 < h) (hv : 0 < v) (hS : PosSet S)
    (ha : 0 < a) (hy : a < y) (he : 0 < e) (heu : e ≤ 1/2) (ht : cap h v < 1) :
    y*area (rowPass k h S 0 v y) ≤ before k h a S 0 v y - rebate k h e S v y := by
  refine le_trans (mul_le_mul_of_nonneg_left (area_biUnion (range v) _) (ha.trans hy).le) ?_
  rw [Finset.mul_sum]
  apply le_trans (sum_le_sum (s:=range v)
    (fun n _ => group_cut hk hh hv hS ha hy he heu ht n))
  simp only [mul_sub,Finset.mul_sum, sum_sub_distrib,before_sum hv,dues_avg ht]
  rw [sum_comm (s:=range v),rebate]
  simp_rw [credit_avg hv ht]
  exact le_rfl

lemma pass_plain (hk : 0 < k) (hh : 0 < h) (hS : PosSet S)
    (ha : 0 < a) (hy : a < y) (c : ℕ → ℝ) :
    y*area (pass k h S c y) ≤ totalBefore k h a S c y := by
  have g := (area_mono (through_rows hS k h y c)).trans (area_biUnion ..)
  refine (mul_le_mul_of_nonneg_left g (ha.trans hy).le).trans ?_
  rw [Finset.mul_sum]
  exact sum_le_sum fun v hv => base_row hk hh (hS v hv) hS ha hy c

lemma pass_sieved (hk : 0 < k) (hh : 0 < h) (hS : PosSet S)
    (ha : 0 < a) (hy : a < y) (he : 0 < e) (heu : e ≤ 1/2) :
    y*area (pass k h S 0 y) ≤ totalBefore k h a S 0 y - totalRebate k h e S y := by
  have g := (area_mono (through_rows hS k h y 0)).trans (area_biUnion ..)
  refine (mul_le_mul_of_nonneg_left g (ha.trans hy).le).trans ?_
  rw [Finset.mul_sum,totalRebate,totalBefore,flexible,sum_filter,← sum_sub_distrib]
  refine sum_le_sum fun v hv => ?_
  split
  · exact cut_row hk hh (hS v hv) hS ha hy he heu ‹_›
  rw [sub_zero]
  exact base_row hk hh (hS v hv) hS ha hy 0

lemma before_band (hk : 0 < k) (hh : 0 < h) (hS : PosSet S)
    (a l u : ℝ) (c : ℕ → ℝ) : Band l u (totalBefore k h a S c) :=
  Band.sum (F:=before k h a S c) (fun v hv =>
    Band.sum (s:=S.erase v) (F:=rate k h a c v)
      (fun w hw => rate_band hk hh (hS v hv) (hS w (mem_erase.mp hw).2) _ _ _ _))

lemma rebate_band (hk : 0 < k) (hh : 0 < h) (hS : PosSet S) (he : 0 < e)
    (l u : ℝ) : Band l u (totalRebate k h e S) := by
  refine Band.sum (s:=flexible h S) (F:=rebate k h e S) (fun v hv =>
    (Band.sum (s:=S.erase v) (F:=returnOne k h e v) (fun w hw => ?_)).sub (Band.const ..))
  exact return_band hk hh he (hS v (mem_filter.mp hv).1) (hS w (mem_erase.mp hw).2) _ _

end Runner
