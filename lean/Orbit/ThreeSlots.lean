import Orbit.RelationTriples

noncomputable section
open Finset
namespace Runner
namespace Trio

abbrev Cell := ℕ × ℕ × ℕ

inductive Slot
  | x | y | z
  deriving DecidableEq, Fintype
open Slot

variable {α : Type*}

def at₃ (u : α × α × α) : Slot → α
  | x => u.1
  | y => u.2.1
  | z => u.2.2

lemma at₃_ext {u v : α × α × α} (h : ∀ a, at₃ u a = at₃ v a) : u = v :=
  Prod.ext (h x) (Prod.ext (h y) (h z))
lemma at₃_zero [Zero α] (a : Slot) : at₃ (0 : α × α × α) a = 0 := by cases a <;> rfl
lemma at₃_sub [Sub α] (u v : α × α × α) (a : Slot) :
    at₃ (u-v) a = at₃ u a - at₃ v a := by cases a <;> rfl

def project (S : Finset ℕ) : Finset Cell := S ×ˢ S ×ˢ S
def Positive (u : Cell) : Prop := ∀ a, 0 < at₃ u a

variable {S : Finset ℕ} {u : Cell} {q : Row} {K : ℕ}
lemma mem_project : u ∈ project S ↔ ∀ a, at₃ u a ∈ S := by
  rw [project,mem_product,mem_product]
  constructor
  · rintro ⟨h,g,e⟩ a
    cases a <;> assumption
  exact fun h => ⟨h x,h y,h z⟩
lemma project_pos (hs : PosSet S) (hu : u ∈ project S) : Positive u :=
  fun a => hs _ (mem_project.mp hu a)

def top₃ (u : Cell) := max u.1 (max u.2.1 u.2.2)
def gcd₃ (u : Cell) := Nat.gcd u.1 (Nat.gcd u.2.1 u.2.2)
def abs₃ (q : Row) : Cell := (q.1.natAbs,q.2.1.natAbs,q.2.2.natAbs)
def asRow (u : Cell) : Row := (u.1,u.2.1,u.2.2)
def length₃ (q : Row) := top₃ (abs₃ q)
def content (q : Row) := gcd₃ (abs₃ q)
def span₃ (u : Cell) := top₃ u / gcd₃ u
def mul₃ (n : ℤ) (q : Row) : Row := (n*q.1,n*q.2.1,n*q.2.2)
def scale₃ (n : ℕ) (u : Cell) : Cell := (n*u.1,n*u.2.1,n*u.2.2)

lemma coord_top (u : Cell) (a : Slot) : at₃ u a ≤ top₃ u := by
  cases a <;> simp only [at₃,top₃] <;> omega

lemma top_attained (u : Cell) : ∃ a, at₃ u a = top₃ u := by
  unfold top₃
  rcases max_choice u.1 (max u.2.1 u.2.2) with h|h
  · exact ⟨x,h.symm⟩
  rcases max_choice u.2.1 u.2.2 with g|g
  · exact ⟨y,(h.trans g).symm⟩
  exact ⟨z,(h.trans g).symm⟩
lemma top_le (h : ∀ a, at₃ u a ≤ K) : top₃ u ≤ K :=
  max_le (h x) (max_le (h y) (h z))

lemma at_abs (q : Row) (a : Slot) : at₃ (abs₃ q) a = (at₃ q a).natAbs := by cases a <;> rfl
lemma at_mul (n : ℤ) (q : Row) (a : Slot) : at₃ (mul₃ n q) a = n*at₃ q a := by cases a <;> rfl
lemma at_scale (n : ℕ) (u : Cell) (a : Slot) : at₃ (scale₃ n u) a = n*at₃ u a := by cases a <;> rfl
lemma at_row (u : Cell) (a : Slot) : at₃ (asRow u) a = ↑(at₃ u a) := by cases a <;> rfl

lemma coord_length (q : Row) (a : Slot) : (at₃ q a).natAbs ≤ length₃ q :=
  (at_abs q a).symm.trans_le (coord_top ..)

lemma length_attained (q : Row) : ∃ a, (at₃ q a).natAbs = length₃ q := by
  obtain ⟨a,h⟩ := top_attained (abs₃ q)
  exact ⟨a,(at_abs ..).symm.trans h⟩

lemma length_le (h : ∀ a, (at₃ q a).natAbs ≤ K) : length₃ q ≤ K :=
  top_le fun a => (at_abs ..).trans_le (h a)

lemma length_box : q ∈ box K ↔ length₃ q ≤ K := by
  rw [box_iff,band_nat,band_nat,band_nat,length₃,top₃,abs₃,max_le_iff,max_le_iff]

lemma full_iff : full q ↔ ∀ a, at₃ q a ≠ 0 := by
  constructor
  · rintro ⟨h,g,e⟩ a
    cases a <;> assumption
  exact fun h => ⟨h x,h y,h z⟩

end Trio
end Runner
