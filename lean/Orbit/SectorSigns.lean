import Orbit.ResidueCosts

noncomputable section
open Finset
namespace Runner
namespace Sectors

/-- A prime needs a sign bit only when no order equals that of the reference. -/
def isolated (S : Finset ℕ) (Z p : ℕ) := ∀ i ∈ S, ord p i ≠ ord p Z
def tinyUp (h : ℕ) (S : Finset ℕ) (Z p : ℕ) :=
  ∃ i ∈ S, ord p Z < ord p i ∧ ord p i+2 ≤ ord p Z+h
def marked (h : ℕ) (S : Finset ℕ) (Z i p : ℕ) :=
  isolated S Z p ∧ ((tinyUp h S Z p ∧ ord p i < ord p Z) ∨
                    (¬tinyUp h S Z p ∧ ord p Z < ord p i))

instance (h : ℕ) (S : Finset ℕ) (Z i p : ℕ) : Decidable (marked h S Z i p) := by
  unfold marked isolated tinyUp; infer_instance

def bit (h : ℕ) (S : Finset ℕ) (Z i p : ℕ) : ℕ := if marked h S Z i p then 1 else 0

def cut (h t a : ℕ) := (a-2*t)/h

variable {h Z i j p : ℕ} {S : Finset ℕ}

lemma mark_change (h₁ : ord p i < ord p Z) (h₂ : ord p Z < ord p j)
    (h₃ : isolated S Z p) : bit h S Z i p ≠ bit h S Z j p := by
  by_cases hb : tinyUp h S Z p
  · simp [bit,marked,h₃,hb,h₁,not_lt_of_ge h₂.le]
  simp [bit,marked,h₃,hb,h₂,not_lt_of_ge h₁.le]

lemma bit_bound (H : ValGap h S) (hi : i ∈ S) (p Z : ℕ)
    (t : bit h S Z i p ≠ 0) :
    bit h S Z i p=1 ∧ (ord p i+2 ≤ ord p Z ∨ ord p Z+h ≤ ord p i+1) := by
  rw [bit] at t ⊢
  split at t
  next e =>
    refine ⟨if_pos e,?_⟩
    rcases e.2 with ⟨⟨j,hj,hj₁,hj₂⟩,h₁⟩|⟨ne,h₂⟩
    · have := H.sep hi hj p (h₁.trans hj₁)
      omega
    exact Or.inr (by_contra fun hh => ne ⟨_,hi,h₂,by omega⟩)
  contradiction

lemma zero_gap (H : ValGap h S) (hi : i ∈ S)
    (hz : ¬isolated S Z p) (lt : ord p i < ord p Z) : ord p i+h ≤ ord p Z := by
  unfold isolated at hz
  push_neg at hz
  obtain ⟨j,hj,e⟩ := hz
  rw [← e]
  exact H.sep hi hj p (lt.trans_eq e.symm)

end Sectors
end Runner
