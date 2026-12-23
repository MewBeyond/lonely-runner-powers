import Orbit.Swept

/-! Decompose the time circle into the common cores, good times, exposed
strips and transitions between two distinct speeds. All bounds below
are one-sided, so these sets may overlap. -/

noncomputable section
open Finset
namespace Runner

def StepAt (k h : ℝ) (c : ℕ → ℝ) (v w : ℕ) (n i : ℤ) (y x : ℝ) :=
  node c v n-reach k v y < node c w i-reach k w y ∧
  node c v n+reach k v y < node c w i+reach k w y ∧
  node c w i-reach k w y ≤ node c v n+reach k v y ∧
  node c v n+inner k h v y ≤ x ∧ x ≤ node c w i-inner k h w y

def pass (k h : ℝ) (S : Finset ℕ) (c : ℕ → ℝ) (y : ℝ) :=
  {x | ∃ v ∈ S, ∃ w ∈ S, v ≠ w ∧ ∃ n i : ℤ, StepAt k h c v w n i y x}

variable {k h a b x y : ℝ} {v w : ℕ} {n i : ℤ} {S : Finset ℕ} {c : ℕ → ℝ}

lemma into_pass (hk : 0 < k) (hS : PosSet S) (hy : 1/k < y)
    (hx : x ∉ cores k h S c y) (hv : v ∈ S) (hw : w ∈ S)
    (hm : Line.Meet (station c) (extent k y) x (v,n) (w,i)) :
    x ∈ pass k h S c y := by
  refine ⟨v,hv,w,hw,diff_meet hk (hS v hv) hy hm,n,i,?_⟩
  obtain ⟨l,r,hl,hm,hr⟩ := hm
  change node c v n ≤ x at l
  change x ≤ node c w i at r
  refine ⟨hl,hr,hm,?_,?_⟩
  · have a : ¬ |x-node c v n| ≤ inner k h v y :=
      fun e => hx ((blanket_mem hS).mpr ⟨v,hv,n,e⟩)
    rw [abs_of_nonneg (sub_nonneg.mpr l)] at a
    linarith
  have a : ¬ |x-node c w i| ≤ inner k h w y :=
    fun e => hx ((blanket_mem hS).mpr ⟨w,hw,i,e⟩)
  rw [abs_of_nonpos (sub_nonpos.mpr r)] at a
  linarith

lemma time_cover (hk : 0 < k) (hS : PosSet S) (hy : 1/k < y)
    (h : ℝ) (c : ℕ → ℝ) :
    Set.univ ⊆ cores k h S c y ∪ (good k S c (1/y) ∪
      ((⋃ v ∈ S, strips k S c v y) ∪ pass k h S c y)) := by
  intro x _
  by_cases hx : x ∈ cores k h S c y
  · exact .inl hx
  right
  by_cases hg : x ∈ good k S c (1/y)
  · exact .inl hg
  right
  have H := standing hk hS hy x c
  have hy' : 0 < y := lt_trans (by positivity) hy
  rcases Line.cover H (has_active hg) with ⟨⟨v,n⟩,h0,hx',he⟩|⟨⟨v,n⟩,h0,hx',he⟩|
      ⟨⟨v,n⟩,⟨w,i⟩,hv,hw,hm⟩
  · obtain ⟨hv,ht⟩ := (H (v,n)).mp h0
    have ho := peg_own (c:=c) (n:=n) hk hS hy hv (e:=1) (by norm_num) (by simpa using he)
    exact .inl (Set.mem_iUnion₂.mpr ⟨v,hv,into_strip (hS v hv)
      (reach_pos hk (hS v hv) hy') ho ht (.inr ⟨rfl,hx'⟩)⟩)
  · obtain ⟨hv,ht⟩ := (H (v,n)).mp h0
    have ho := peg_own (c:=c) (n:=n) hk hS hy hv (e:=-1) (by norm_num) (by simpa using he)
    exact .inl (Set.mem_iUnion₂.mpr ⟨v,hv,into_strip (hS v hv)
      (reach_pos hk (hS v hv) hy') ho ht (.inl ⟨rfl,hx'⟩)⟩)
  exact .inr (into_pass hk hS hy hx hv hw hm)

lemma handoff (hk : 0 < k) (hS : PosSet S) (hy : 1/k < y) (h : ℝ) (c : ℕ → ℝ) :
    y*(1-area (cores k h S c y)) ≤ y * survival k S c (1/y) + fees k S c y +
      y*area (pass k h S c y) := by
  have hy' : 0 < y := lt_trans (by positivity) hy
  have h1 := area_mono (time_cover hk hS hy h c)
  rw [area_all] at h1
  replace h1 := h1.trans ((area_union ..).trans (add_le_add le_rfl
    ((area_union ..).trans (add_le_add le_rfl ((area_union ..).trans
      (add_le_add (area_biUnion S _) le_rfl))))))
  have h2 : y*(∑ v ∈ S, area (strips k S c v y)) ≤ fees k S c y := by
    rw [Finset.mul_sum]
    exact sum_le_sum fun v hv => strip_bound hk (hS v hv) hy' S c
  unfold survival
  linarith only [mul_le_mul_of_nonneg_left h1 hy'.le,h2]

theorem exposure (hk : 0 < k) (hS : PosSet S) (ha : 1/k ≤ a) (hab : a ≤ b)
    {L U : ℝ → ℝ} (hL : Band a b L) (hU : Band a b U)
    (hl : ∀ y ∈ Set.Ioo a b, L y ≤ y*(1-area (cores k h S c y)))
    (hu : ∀ y ∈ Set.Ioo a b, y*area (pass k h S c y) ≤ U y) :
    avg a b L ≤ b^2 * survival k S c (1/b) + avg a b U := by
  have h0 : 0 < a := lt_of_lt_of_le (by positivity) ha
  have h1 := (outside_all h0 b k S c).1
  have h2 := fees_band k a b S c
  refine le_trans (avg_mono hL ((h1.add h2).add hU) (fun y hy =>
    (hl y hy).trans ((handoff hk hS (ha.trans_lt hy.1) h c).trans
      (add_le_add le_rfl (hu y hy))))) ?_
  rw [avg_add (h1.add h2) hU,avg_add h1 h2]
  exact add_le_add (fee_total hk hS ha hab c) le_rfl

end Runner
