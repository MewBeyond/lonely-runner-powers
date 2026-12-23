import Orbit.TwoAverages

/-! An index consists of a speed and a residue at that speed. The
selector retains at most one representative for each rational center. -/

noncomputable section
open Finset
namespace Runner

abbrev Slot := ℕ × ℕ
abbrev Row := Slot → Sample → ℝ
abbrev Panel := ℕ → ℕ → ℝ
abbrev Schedule := ℕ → Tile

def slots (S : Finset ℕ) : Finset Slot := S.biUnion (fun v => {v} ×ˢ range v)
def center (i : Slot) := site i.1 i.2
def light (f : Panel) (i : Slot) := f i.1 i.2

def flash (f : Panel) (I : Schedule) (b : ℝ) : Row :=
  fun i p => light f i * (I i.1).test (p.2+b*p.1-center i)

def totalMass (S : Finset ℕ) (f : Panel) (I : Schedule) :=
  ∑ v ∈ S, (I v).massAt v (f v)

def single (S : Finset ℕ) (F : Row) (p : Sample) :=
  ∑ i ∈ slots S, F i p
def distinctProd (S : Finset ℕ) (F G : Row) (p : Sample) :=
  ∑ i ∈ slots S, ∑ j ∈ slots S, bit (center i ≠ center j) * (F i p * G j p)
def Readable (S : Finset ℕ) (F : Row) := ∀ i ∈ slots S, Tame (F i)

variable {S : Finset ℕ} {f g : Panel} {F G : Row} {i : Slot} {η T : ℝ}

lemma mem_slots : i ∈ slots S ↔ i.1 ∈ S ∧ i.2 ∈ range i.1 := by
  simp only [slots,mem_biUnion,mem_product,mem_singleton]
  simp

lemma sum_slots {A : Type*} [AddCommMonoid A] (S : Finset ℕ) (f : Slot → A) :
    ∑ i ∈ slots S, f i = ∑ v ∈ S, ∑ n ∈ range v, f (v,n) := by
  have h : (S : Set ℕ).PairwiseDisjoint (fun v => {v} ×ˢ range v) := by
    rw [pairwiseDisjoint_iff]
    rintro i _ j _ ⟨⟨k,n⟩,h⟩
    simp only [mem_inter,mem_product,mem_singleton] at h
    exact h.1.1.symm.trans h.2.1
  rw [slots,sum_biUnion h]
  exact sum_congr rfl fun v _ => by rw [sum_product,sum_singleton]

lemma flash_readable (S : Finset ℕ) (f : Panel) (I : Schedule) (b : ℝ) :
    Readable S (flash f I b) :=
  fun i _ => ((I i.1).tame.comp (u:=fun p : Sample => p.2+b*p.1-center i)
    (by fun_prop)).scale _

lemma Readable.single_tame (h : Readable S F) : Tame (single S F) :=
  Tame.sum h
lemma Readable.distinct_tame (h : Readable S F) (g : Readable S G) : Tame (distinctProd S F G) :=
  Tame.sum (F:=fun i p => ∑ j ∈ slots S, bit (center i ≠ center j)*(F i p * G j p))
    fun i hi => Tame.sum (F:=fun j p => bit (center i ≠ center j)*(F i p * G j p))
      fun j hj => ((h i hi).mul (g j hj)).scale _

lemma single_scan (h : Readable S F) (η T : ℝ) :
    scan η T (single S F) = ∑ i ∈ slots S, scan η T (F i) := scan_sum h η T

lemma distinct_scan (h : Readable S F) (g : Readable S G) (η T : ℝ) :
    scan η T (distinctProd S F G) =
      ∑ i ∈ slots S, ∑ j ∈ slots S, bit (center i ≠ center j) *
        scan η T (fun p => F i p * G j p) := by
  let A := fun i j p => bit (center i ≠ center j) * (F i p * G j p)
  have h1 (i) (hi : i ∈ slots S) (j) (hj : j ∈ slots S) : Tame (A i j) :=
    ((h i hi).mul (g j hj)).scale _
  have h2 (i) (hi : i ∈ slots S) := Tame.sum (h1 i hi)
  refine (scan_sum h2 η T).trans (sum_congr rfl fun i hi => ?_)
  rw [scan_sum (h1 i hi)]
  exact sum_congr rfl fun j _ => scan_scale ..
end Runner
