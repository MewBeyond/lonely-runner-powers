import Orbit.WeightBound

/-! Each row certifies a closed subinterval by rational bounds on the
terms of the covering estimate. Sixteen rows exhaust each size range. -/

noncomputable section
open Finset
namespace Runner

def sizeLimit (j : ℕ) (H r : ℝ) := if j = 30 then 8*r/H else 1/2^28
def SizeClass (j : ℕ) (k : ℝ) := (j=30 ∧ k < 2^28) ∨ (j=232 ∧ 2^28 ≤ k)
def checkpoint (i : ℕ) : ℝ := i/64000000

def RowOK (j : ℕ) (a b c H eps l r t e z : ℝ) : Prop :=
  0 ≤ l ∧ 0 < t ∧ t ≤ 1 ∧ 0 < e ∧ e ≤ 1/12 ∧ 0 ≤ z ∧
  widthJ j a b * (r+fog) ≤ (1-t)^2 ∧ sizeLimit j H r ≤ z^9 ∧
  overhead a c e l r < t^2 ∧
  t^3 * chargeBound H eps z (sizeLimit j H r) < (t^2-overhead a c e l r)^2

def PanelOK (j : ℕ) (a b c H eps : ℝ) :=
  ∀ q ∈ Set.Icc (0:ℝ) delta, ∃ l r t e z,
    l ≤ q ∧ q ≤ r ∧ RowOK j a b c H eps l r t e z

variable {j i : ℕ} {k h a b c T H eps r t e z : ℝ} {S : Finset ℕ}

lemma SizeClass.license (hj : SizeClass j k) : sharpColor k j := by
  rcases hj with ⟨rfl,h⟩|⟨rfl,-⟩
  · exact sharp_30 h
  exact .inr rfl

lemma SizeClass.limit (hj : SizeClass j k) (M : Midway k h S)
    (hh : 1 ≤ H) (hr : blockTax k h S ≤ r) : 1 ≤ H*k*sizeLimit j H r := by
  have hk := M.kpos
  have hp : 0 < H := by linarith
  rcases hj with ⟨rfl,-⟩|⟨rfl,hl⟩
  · rw [sizeLimit,if_pos rfl]
    have h0 := M.diagonal.trans (M.self_le.trans hr)
    field_simp at h0 ⊢
    linarith
  rw [sizeLimit,if_neg (by norm_num)]
  field_simp
  nlinarith

lemma from_rows (hj : ∀ i < 16, ∃ t e z,
    RowOK j a b c H eps
      (checkpoint i) (checkpoint (i+1)) t e z) :
    PanelOK j a b c H eps := by
  intro q hq
  have g : ∀ n ≤ 16, q ≤ checkpoint n → ∃ l r t e z, l ≤ q ∧ q ≤ r ∧
      RowOK j a b c H eps l r t e z := by
    intro n
    induction n with
    | zero =>
      intro _ h
      obtain ⟨t,e,z,hz⟩ := hj 0 (by decide)
      exact ⟨_,_,_,_,_,by simpa [checkpoint] using hq.1,
        h.trans (by norm_num [checkpoint]),hz⟩
    | succ n ih =>
      intro hn h
      rcases le_total q (checkpoint n) with hl|hl
      · exact ih (by omega) hl
      obtain ⟨t,e,z,hz⟩ := hj n hn
      exact ⟨_,_,_,_,_,hl,h,hz⟩
  exact g 16 le_rfl (hq.2.trans (by norm_num [checkpoint,delta]))

lemma PanelOK.reject (P : PanelOK j a b c H eps) (G : Gauge a b c T H eps)
    (M : Midway k h S) (hj : SizeClass j k) {u : ℝ} (hu : 1/2 ≤ u) (hu' : u ≤ 1) :
    delta < margin k S u := by
  by_contra! hp
  have hq := block_nn M.kpos M.width M.pos
  have hq' := (M.lower hu hu').trans hp
  obtain ⟨l,r,t,e,z,hl,hr,hl0,ht,ht',he,he',hz,g,hz',hf,hf'⟩ := P _ ⟨hq,hq'⟩
  have hs : t ≤ midFrac k h a b S := by
    have hg := (M.concentration G.a0 G.b0 hj.license).trans
      ((mul_le_mul_of_nonneg_left (add_le_add hr le_rfl)
        (by unfold widthJ;positivity : 0 ≤ widthJ j a b)).trans g)
    nlinarith
  exact weight_contradiction ht hs (overhead_nn he he' hl0 (hl.trans hq') (hq.trans hr))
    (charge_pos G.Hpos G.lp G.up hz) hf hf'
    (G.estimate M hu hu' hp hl hr he he')
    (G.estimate_weight M hz (hj.limit M G.hp hr) hz')

end Runner
