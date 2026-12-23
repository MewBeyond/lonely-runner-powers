import Orbit.OrderBudget

noncomputable section
open Finset
namespace Runner
namespace Trio
open Slot Twelve

def coeffTimes (u e : Cell) : Cell := (u.1*e.1,u.2.1*e.2.1,u.2.2*e.2.2)

def Wide (u : Cell) : Prop :=
  ∀ p a b, ord p (at₃ u a) < ord p (at₃ u b) →
    ord p (at₃ u a)+4 ≤ ord p (at₃ u b)

variable {u e t : Cell} {p g : ℕ}

lemma coeff_coord (u e : Cell) (i) :
    at₃ (coeffTimes u e) i = at₃ u i * at₃ e i := by cases i <;> rfl

lemma coeff_pos (hu : Positive u) (he : Positive e) : Positive (coeffTimes u e) :=
  fun i => by rw [coeff_coord];exact Nat.mul_pos (hu i) (he i)

lemma volume₃_ord (hu : Positive u) (p : ℕ) :
    ord p (volume₃ u) = ord p u.1 + (ord p u.2.1 + ord p u.2.2) := by
  have h₁ : 0 < u.1 := hu x
  have h₂ : 0 < u.2.1 := hu y
  have h₃ : 0 < u.2.2 := hu z
  rw [volume₃,ord_mul h₁ (Nat.mul_pos h₂ h₃),ord_mul h₂ h₃]

lemma least_zero (hu : Positive u) (hg : gcd₃ u = 1) (p : ℕ) :
    ord p u.1 = 0 ∨ ord p u.2.1 = 0 ∨ ord p u.2.2 = 0 := by
  have h := hu.common p
  rw [hg,show ord p 1=0 by simp [ord]] at h
  omega

lemma defect_all (hu : Positive u) (he : Positive e) (ht : Positive t)
    (hg : 0 < g) (hs : scale₃ g t = coeffTimes u e) (hr : gcd₃ t=1)
    (hu' : gcd₃ u=1) (hw : Wide u) (ha : Adds t) (p : ℕ) :
    ord p g + defect (ord p (volume₃ t)) ≤ ord p (volume₃ e) := by
  have H (i : Slot) : ord p g + ord p (at₃ t i) = ord p (at₃ u i) + ord p (at₃ e i) := by
    rw [← ord_mul hg (ht i),← at_scale,hs,coeff_coord,ord_mul (hu i) (he i)]
  rw [volume₃_ord ht,volume₃_ord he]
  have hx := H x
  have hy := H y
  have hz := H z
  simp only [at₃] at hx hy hz
  have h := least_zero hu hu' p
  rcases ha.valuation hr p with ⟨a,b⟩|⟨a,c⟩|⟨b,c⟩
  · rw [a,add_zero] at hx
    rw [b,add_zero] at hy
    rw [a,b,zero_add,zero_add]
    have e := defect_one hz hx hy (by tauto) (hw p x z) (hw p y z)
    linarith only [e]
  · rw [a,add_zero] at hx
    rw [c,add_zero] at hz
    rw [a,c,zero_add,add_zero]
    have e := defect_one hy hx hz (by tauto) (hw p x y) (hw p z y)
    linarith only [e]
  rw [b,add_zero] at hy
  rw [c,add_zero] at hz
  rw [b,c,add_zero,add_zero]
  exact defect_one hx hy hz h (hw p y x) (hw p z x)

end Trio
end Runner
