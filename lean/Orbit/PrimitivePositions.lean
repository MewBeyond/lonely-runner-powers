import Orbit.LatticeTotal

noncomputable section
open Finset
namespace Runner
namespace Trio

def HasPrimitive (u : Cell) (U : ℕ) := ∃ p ∈ listed u U, content p = 1
instance (u : Cell) (U : ℕ) : Decidable (HasPrimitive u U) := by
  unfold HasPrimitive;infer_instance

def positions (S : Finset ℕ) (j : ℕ) :=
  (project S).filter fun u => HasPrimitive u (2^j)
def linePrice (t : ℝ) (κ j : ℕ) := 2+κ+t-j
def lineBill (S : Finset ℕ) (t : ℝ) (κ : ℕ) (I : Finset ℕ) :=
  account I (positions S) (linePrice t κ)
def upperRange (J K : ℕ) := (range (K+1)).filter (fun i => J ≤ i)

variable {S : Finset ℕ} {u : Cell} {r : Row} {t : ℝ} {κ j K : ℕ}

lemma pos_iff : u ∈ positions S j ↔ u ∈ project S ∧ HasPrimitive u (2^j) := mem_filter

lemma Pure.pay (g : Pure u K r) (hk : (K:ℝ) = bp (κ+t)) (hr : 2^j < 2*length₃ r) :
    ((listed u K).card:ℝ) ≤ bp (linePrice t κ j) := by
  have h1 := length_pos (full_ne (mem_listed.mp g.1).2.1)
  have h2 : bp j ≤ 2*length₃ r := by rw [bp_nat]; exact_mod_cast hr.le
  have h3 : bp (j-1) ≤ length₃ r := by
    rw [bp_sub,bp_one];linarith
  refine g.count.trans ?_
  rw [← div_eq_mul_one_div, hk,show 2*bp (κ+t) = bp (1+(κ+t)) by rw [bp_add 1,bp_one]]
  exact (bp_scale le_rfl h3).trans_eq (by unfold linePrice;congr 1;ring)

lemma Pure.account (g : Pure u K r) (hu : u ∈ project S) (hk : (K:ℝ)=bp (κ+t)) (J : ℕ) :
    ((listed u K).card:ℝ) ≤ lineBill S t κ (range J) u + lineBill S t κ (upperRange J K) u := by
  obtain ⟨hl,hf,he⟩ := mem_listed.mp g.1
  obtain ⟨i,hi,h1,h2⟩ := below_double (length₃ r) (length_pos (full_ne hf))
  have hp : u ∈ positions S i :=
    pos_iff.mpr ⟨hu,r,mem_listed.mpr ⟨h1,hf,he⟩,g.2.1⟩
  refine (g.pay hk h2).trans ?_
  rcases lt_or_ge i J with h|h
  · exact le_add_of_le_of_nonneg (charged (mem_range.mpr h) hp) (account_nn ..)
  have hh : i ∈ upperRange J K :=
    mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp hi).trans_le (Nat.succ_le_succ hl)),h⟩
  exact le_add_of_nonneg_of_le (account_nn ..) (charged hh hp)

lemma triple_budget (hs : PosSet S) (hu : u ∈ project S) (ht : 0≤t)
    (hk : (K:ℝ)=bp (κ+t)) (J : ℕ) :
    cost₃ (bp (t/10)) K u.1 u.2.1 u.2.2 ≤ bill S t κ u +
      (lineBill S t κ (range J) u + lineBill S t κ (upperRange J K) u) := by
  have hp := project_pos hs hu
  unfold cost₃
  split
  next he =>
    have h : bp (t/10)<span₃ u := he.1.trans_le (Nat.cast_le.mpr hp.high_le)
    rcases row_count_cases hp K with g|⟨r,g⟩
    · exact le_add_of_le_of_nonneg (g.trans (pay_lattice ht hu h hk))
        (add_nonneg (account_nn ..) (account_nn ..))
    exact le_add_of_nonneg_of_le (account_nn ..) (g.account hu hk J)
  exact add_nonneg (account_nn ..) (add_nonneg (account_nn ..) (account_nn ..))

end Trio
end Runner
