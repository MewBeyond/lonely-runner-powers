import Orbit.LineTotals
import Orbit.Regimes

noncomputable section
open Finset
namespace Runner
namespace Trio

def start₃ : ℕ := 2^36
def start₄ : ℕ := 14400

def fixedSet (S : Finset ℕ) (q : Row) := (project S).filter fun u => dot u q = 0
def FixedBound (S : Finset ℕ) :=
  ∀ q : Row, full q → ((fixedSet S q).card:ℝ) ≤ (S.card:ℝ)^2/bp (5*start₃/2)
def HeightBound (S : Finset ℕ) :=
  ∀ u ∈ project S, ∀ (q : Row) (U : ℕ), q ∈ listed u U →
    (span₃ u:ℝ) ≤ bp 90 * (U:ℝ)^46

variable {S : Finset ℕ} {t : ℝ} {q : Row} {U : ℕ}

def nonzeroBox (U : ℕ) : Finset Row := alphabet U ×ˢ alphabet U ×ˢ alphabet U

lemma nonzero_mem : q ∈ nonzeroBox U ↔ length₃ q ≤ U ∧ full q := by
  rw [← length_box,box_iff,full,nonzeroBox]
  simp only [mem_product,alphabet,mem_erase]
  tauto

lemma nonzero_card (U : ℕ) : (nonzeroBox U).card = (2*U)^3 := by
  simp only [nonzeroBox,card_product,alphabet_card]
  ring

lemma initial_union (S : Finset ℕ) (j : ℕ) :
    positions S j ⊆ (nonzeroBox (2^j)).biUnion (fixedSet S) := by
  intro u hu
  obtain ⟨e,p,hp,-⟩ := pos_iff.mp hu
  obtain ⟨hh,hf,hg⟩ := mem_listed.mp hp
  exact mem_biUnion.mpr ⟨p,nonzero_mem.mpr ⟨hh,hf⟩,mem_filter.mpr ⟨e,hg⟩⟩

lemma FixedBound.position (h : FixedBound S) (ht : (S.card:ℝ) = bp t) (j : ℕ) :
    ((positions S j).card:ℝ) ≤ bp (2*t+3-5*start₃/2 + 3*j) := by
  have he := (card_le_card (initial_union S j)).trans card_biUnion_le
  have hu := sum_le_sum (s:=nonzeroBox (2^j)) fun q hq =>
    h q (nonzero_mem.mp hq).2
  rw [sum_const,nsmul_eq_mul,nonzero_card] at hu
  refine (Nat.cast_le.mpr he).trans ?_
  rw [Nat.cast_sum]
  refine hu.trans_eq ?_
  rw [ht,Nat.cast_pow,Nat.cast_mul,bp_cast,Nat.cast_ofNat,
    show (2:ℝ)*bp j = bp (1+j) by rw [bp_add,bp_one],
    bp_pow,bp_pow,← bp_sub,← bp_add]
  push_cast
  congr 1
  ring

lemma FixedBound.small (h : FixedBound S) (ht : (S.card:ℝ)=bp t) :
    SmallLines S start₃ cubicBudget t := by
  refine ⟨3,2*t+3-5*start₃/2,by norm_num,?_,fun j _ => h.position ht j⟩
  norm_num [cubicBudget,start₃];linarith

lemma HeightBound.position (h : HeightBound S) (hs : PosSet S) (H : ValGap 4 S)
    (ht : (S.card:ℝ)=bp t) (j : ℕ) :
    ((positions S j).card:ℝ) ≤ bp (t+68+(69/2)*j) := by
  have e : positions S j ⊆ shortSet S (bp (90+46*j)) := by
    intro u hu
    obtain ⟨hu,q,hq,-⟩ := pos_iff.mp hu
    refine short_iff.mpr ⟨hu,(h u hu q _ hq).trans_eq ?_⟩
    rw [bp_cast,bp_pow,← bp_add]
    push_cast
    congr 1
    ring
  exact ((Nat.cast_le.mpr (card_le_card e)).trans (count_four_bp hs H ht _)).trans
    (bp_mono (by linarith))

lemma HeightBound.small (h : HeightBound S) (hs : PosSet S) (H : ValGap 4 S)
    (ht : (S.card:ℝ)=bp t) (hx : 500000≤t) : SmallLines S start₄ quarticBudget t := by
  refine ⟨69/2,t+68,by norm_num,?_,fun j _ => h.position hs H ht j⟩
  norm_num [quarticBudget,start₄];linarith

end Trio
end Runner
