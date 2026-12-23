import Orbit.CutCredit

noncomputable section
open Finset
namespace Runner

def segment (k h : ℝ) (S : Finset ℕ) (c : ℕ → ℝ) (v n : ℕ) (y : ℝ) :=
  {x | ∃ w ∈ S.erase v, ∃ j i : ℤ, StepAt k h c v w n j y (x-i)}
def rowPass (k h : ℝ) (S : Finset ℕ) (c : ℕ → ℝ) (v : ℕ) (y : ℝ) :=
  ⋃ n ∈ range v, segment k h S c v n y

variable {k h x y a e : ℝ} {v n : ℕ} {S : Finset ℕ} {c : ℕ → ℝ}

lemma through_rows (hS : PosSet S) (k h y : ℝ) (c : ℕ → ℝ) :
    pass k h S c y ⊆ ⋃ v ∈ S, rowPass k h S c v y := by
  rintro x ⟨v,hv,w,hw,hne,n,m,ht⟩
  obtain ⟨j,hj,i,rfl⟩ := normalize_node (hS v hv) n
  refine Set.mem_iUnion₂.mpr ⟨v,hv,Set.mem_iUnion₂.mpr ⟨j,hj,w,
    mem_erase.mpr ⟨hne.symm,hw⟩,m-w*i,i,?_⟩⟩
  exact step_back (hS v hv) (hS w hw) i ht

lemma group_le (hk : 0 < k) (hh : 0 < h) (hv : 0 < v) (hS : PosSet S)
    (ha : 0 < a) (hy : a < y) {C : ℝ} (hc : 0 ≤ C)
    (hu : ∀ w ∈ S.erase v, priceAt k h a c v w n y ≤ C) :
    y*area (segment k h S c v n y) ≤ C := by
  let L := node c v n + inner k h v y
  have hy' := ha.trans hy
  have hs : segment k h S c v n y ⊆ arc L (L+C/y) := by
    rintro x ⟨w,hw,j,i,hp⟩
    have hw' := mem_erase.mp hw
    have hg := (step_paid hk hh hv (hS w hw'.2) hw'.1.symm ha hy hp).trans (hu w hw)
    obtain ⟨-,-,-,inside,-⟩ := hp
    refine ⟨i,inside,?_⟩
    exact le_add_of_sub_left_le (by
      rw [le_div_iff₀ hy',mul_comm]
      exact hg)
  refine (mul_le_mul_of_nonneg_left ((area_mono hs).trans (arc_upper ..)) hy'.le).trans ?_
  rw [add_sub_cancel_left,max_eq_left (div_nonneg hc hy'.le),mul_div_cancel₀ _ hy'.ne']

lemma group_base (hk : 0 < k) (hh : 0 < h) (hv : 0 < v) (hS : PosSet S)
    (ha : 0 < a) (hy : a < y) (n : ℕ) (c : ℕ → ℝ) :
    y*area (segment k h S c v n y) ≤ ∑ w ∈ S.erase v, priceAt k h a c v w n y := by
  have p : ∀ w ∈ S.erase v, 0 ≤ priceAt k h a c v w n y :=
    fun _ hw => price_nn hk hh hv (hS _ (mem_erase.mp hw).2) ..
  exact group_le hk hh hv hS ha hy (sum_nonneg p) (fun _ hw => single_le_sum p hw)

lemma group_cut (hk : 0 < k) (hh : 0 < h) (hv : 0 < v) (hS : PosSet S)
    (ha : 0 < a) (hy : a < y) (he : 0 < e) (heu : e ≤ 1/2) (ht : cap h v < 1)
    (n : ℕ) :
    y*area (segment k h S 0 v n y) ≤ (∑ w ∈ S.erase v, priceAt k h a 0 v w n y) -
      sieveWt v n * ((∑ w ∈ S.erase v, credit k h e v w n y)-allowance k h e) := by
  have p : ∀ w ∈ S.erase v, 0 ≤ priceAt k h a 0 v w n y - credit k h e v w n y :=
    fun _ hw => sub_nonneg.mpr (credit_price hk hh he heu hv (hS _ (mem_erase.mp hw).2)
      ht _ _ _)
  have g : y*area (segment k h S 0 v n y) ≤
      (∑ w ∈ S.erase v, (priceAt k h a 0 v w n y - credit k h e v w n y)) + allowance k h e := by
    have hn : 0 ≤ allowance k h e := by unfold allowance;positivity
    apply group_le hk hh hv hS ha hy (add_nonneg (sum_nonneg p) hn)
    intro w hw
    exact le_trans (le_of_eq (sub_add_cancel _ (credit k h e v w n y)).symm)
      (add_le_add (single_le_sum p hw) (cred_le hk hh he hv (hS _ (mem_erase.mp hw).2) n y))
  rw [sum_sub_distrib] at g
  obtain ⟨hl,hu⟩ := sieve_range v n
  have f := group_base hk hh hv hS ha hy n 0
  have := sub_nonneg.mpr hu
  linear_combination (1-sieveWt v n)*f + sieveWt v n*g

end Runner
