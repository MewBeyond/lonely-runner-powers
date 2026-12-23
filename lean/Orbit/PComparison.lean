import Orbit.SlotOverlap

noncomputable section
open Finset
namespace Runner
namespace Rational
namespace Profile
variable (A : Profile)

def data (f : ℕ → Table) := fun p => shifted p (A.rate p) (f p)

/-- The left hand side of P, Theorem 2.1, with the scalar contacts
written as integrals. Off the finite support J all gains vanish. -/
def heightSum (F : Frame) (J : Finset ℕ) (f : ℕ → Table) :=
  ∑ p ∈ J, (gain p A.a A.T (A.data f p) - overlap p A.a A.T/2 -
    A.rate p * F.height (A.first p))

lemma charges (F : Frame) {J : Finset ℕ} (h : A.I ⊆ J) :
    ∑ p ∈ J, A.rate p * F.height (A.first p) =
    ∑ p ∈ A.I, A.w p * F.height (A.α p) := by
  refine Eq.trans (sum_subset h ?_).symm ?_
  · intro p _ hp
    simp [rate,hp]
  apply sum_congr rfl
  intro p hp
  simp [first,rate,hp]

end Profile

/-- P, Theorem 2.1 and Lemma 2.2, rational single-interval
specialization. Pivots records only necessary conditions, using
the original two rows of every flag. -/
def PInput : Prop :=
  ∀ (A : Profile) (F : Frame), A.EveryLine → ∀ β : ℕ → Line,
    (∀ p, wedge (A.first p) (β p) = 1) →
    ∃ (J : Finset ℕ) (f : ℕ → Table),
      A.I ⊆ J ∧ (∀ p, Nat.Prime p → (p:ℝ) ≤ A.T → p ∈ J) ∧
      (∀ p ∈ J, Nat.Prime p ∧ Pivots p A.a A.T (A.first p) (β p) (f p)) ∧
      A.heightSum F J f ≤ A.mass * F.height mark + (arch A.a A.T + reflection A.a A.T)/2

theorem PInput.specialize (h : PInput) : P := by
  intro A F hs
  obtain ⟨β,hβ⟩ := A.exists_second
  obtain ⟨J,f,hJ,hp,hr,e⟩ := h A F hs.every β hβ
  refine ⟨J,A.data f,⟨hJ,hp,?_⟩,?_⟩
  · intro p h
    obtain ⟨k,g⟩ := hr p h
    refine ⟨k,?_⟩
    have y := g.reads (hβ p) (A.rate p)
    by_cases hi : p ∈ A.I <;> simpa only [Profile.data,Profile.first,Profile.rate,hi,
      ↓reduceIte] using y
  unfold Profile.heightSum at e
  rw [sum_sub_distrib,A.charges F hJ] at e
  have u : ∑ p ∈ J, (gain p A.a A.T (A.data f p) - overlap p A.a A.T/2) =
      ∑ p ∈ J, (gain p A.a A.T (A.data f p) - scalar p A.a A.T) :=
    sum_congr rfl fun p hp => by rw [scalar_eq (hr p hp).1 A.span]
  rwa [u] at e

end Rational
end Runner
