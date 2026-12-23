import Orbit.CountingTools

noncomputable section
open Finset
namespace Runner
namespace Graphs

structure Graph where
  S : Finset ℤ
  P : Finset ℤ
  a : ℤ
  b : ℤ
  left : a ≠ 0
  right : b ≠ 0
  cap : P.card ≤ S.card
  positive : S.Nonempty

namespace Graph
variable (G : Graph)

def places : ℝ := G.S.card
def value (x u : ℤ) := G.a*x + G.b*u
def neighborhood (u : ℤ) := G.S.filter fun x => G.value x u ∈ G.P
def together (x y : ℤ) := G.S.filter fun u => x ∈ G.neighborhood u ∧ y ∈ G.neighborhood u
def density (δ : ℝ) := δ*G.places^2 ≤ ∑ u ∈ G.S, ((G.neighborhood u).card:ℝ)
def bar (δ : ℝ) := δ^2*G.places/128
def poor (δ : ℝ) (x y : ℤ) := ((G.together x y).card:ℝ) < G.bar δ
instance (δ : ℝ) (x y : ℤ) : Decidable (G.poor δ x y) := by unfold poor;infer_instance
def load (δ : ℝ) (A : Finset ℤ) (x : ℤ) := A.filter (G.poor δ x)
def defects (δ : ℝ) (A : Finset ℤ) := ∑ x ∈ A, ((G.load δ A x).card:ℝ)

lemma places_pos : 0 < G.places :=
  Nat.cast_pos.mpr (card_pos.mpr G.positive)

lemma poor_comm (δ : ℝ) (x y : ℤ) : G.poor δ x y ↔ G.poor δ y x := by
  simp only [poor,together,and_comm]

lemma neighbors_sub (u : ℤ) : G.neighborhood u ⊆ G.S := filter_subset ..

lemma defective_expand (δ : ℝ) (A : Finset ℤ) (hs : A ⊆ G.S) :
    G.defects δ A =
      ∑ x ∈ G.S, ∑ y ∈ G.S, if G.poor δ x y then
        (if x ∈ A ∧ y ∈ A then (1:ℝ) else 0) else 0 := by
  unfold defects load
  symm
  have hu : (G.S.filter fun x => x ∈ A) = A :=
    by ext x;simp only [mem_filter,and_iff_right_iff_imp];exact fun h => hs h
  have e (x y : ℤ) : (if G.poor δ x y then (if x ∈ A ∧ y ∈ A then (1:ℝ) else 0) else 0) =
      (if x ∈ A then if y ∈ A then if G.poor δ x y then (1:ℝ) else 0 else 0 else 0) := by
    split_ifs <;> tauto
  simp_rw [e,sum_ite_irrel, sum_const_zero,← sum_filter,hu,sum_const,nsmul_eq_mul,mul_one]

end Graph
end Graphs
end Runner
