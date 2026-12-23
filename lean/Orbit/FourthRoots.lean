import Orbit.ChartDepth

noncomputable section
open Finset
namespace Runner
namespace Twelve
variable {p : ℕ} {A : Cover p} {t : A.K} {a m : ℕ}

def rationalLoss (a : ℕ) : ℝ := if a=0 then 1 else 0
def stemLoss (p a m : ℕ) : ℝ := rationalLoss a - (m-a:ℕ)/4 + 2*two p

/-- The fourth power of the integral root, up to reciprocation, is
a nonzero rational different from one. Here a is the order in A. -/
structure Stem (A : Cover p) (a m : ℕ) (t : A.K) : Prop where
  nz : t ≠ 0
  away : 1-t^4 ≠ 0
  ord₄ : A.v (t^4) = (m-a:ℕ)
  difference : A.v (1-t^4) = a
  rational : A.LogOK (rationalLoss a) (t^4)

structure Low (a m : ℕ) : Prop where
  small : m=1 ∨ m=2
  unique : a=0 ∨ a=m

lemma Low.bounds (h : Low a m) (p : ℕ) :
    2*two p ≤ stemLoss p a m ∧ stemLoss p a m ≤ 1+2*two p := by
  obtain ⟨h₁,h₂⟩ := h
  rcases h₂ with rfl|rfl <;> rcases h₁ with rfl|rfl <;>
    norm_num [stemLoss,rationalLoss]

namespace Stem
variable (ht : Stem A a m t)
include ht

lemma next : Stem A a m (A.i*t) := by
  have e : (A.i*t)^4 = t^4 := by
    rw [mul_pow,show A.i^4 = (A.i^2)^2 by ring,A.i_sq];ring
  exact ⟨mul_ne_zero A.i_nz ht.nz,by rw [e];exact ht.away,
    by rw [e];exact ht.ord₄,by rw [e];exact ht.difference,by rw [e];exact ht.rational⟩

lemma rootVal : A.v t = (m-a:ℕ)/4 := by
  have h := ht.ord₄
  rw [A.pow ht.nz] at h
  push_cast at h;linarith

lemma integral : A.AtLeast 0 t :=
  Or.inr (ht.rootVal.symm ▸ (by positivity : (0:ℝ) ≤ (m-a:ℕ)/4))

lemma regular : A.Smooth (stemLoss p a m) t := by
  have hr : 0 ≤ rationalLoss a := by unfold rationalLoss;split <;> norm_num
  apply (ht.rational.root hr (by decide) ht.nz).smooth
  rw [ht.rootVal,stemLoss]
  norm_num [A.vfour]
  linarith

lemma plus_ne : 1+t ≠ 0 := by
  intro e
  have h : t = -1 := eq_neg_of_add_eq_zero_right e
  apply ht.away
  rw [h];ring
lemma minus_ne : 1-t ≠ 0 := by
  intro e
  rw [← sub_eq_zero.mp e] at ht
  exact ht.away (by ring)

def depth (A : Cover p) (t : A.K) := A.v (1+t)+A.v (1-t)

lemma depth_sum : depth A t+depth A (A.i*t) = a := by
  have he : ((1+t)*(1-t))*((1+A.i*t)*(1-A.i*t))=1-t^4 := by
    linear_combination (t^4-t^2)*A.i_sq
  unfold depth
  rw [← A.times _ _ ht.plus_ne ht.minus_ne,← A.times _ _ ht.next.plus_ne ht.next.minus_ne,
    ← A.times _ _ (mul_ne_zero ht.plus_ne ht.minus_ne)
      (mul_ne_zero ht.next.plus_ne ht.next.minus_ne),he,ht.difference]

lemma nonneg : 0 ≤ A.v (1+t) ∧ 0 ≤ A.v (1-t) := by
  have h : A.AtLeast 0 1 := Or.inr A.one.ge
  exact ⟨(h.add ht.integral).of_ne ht.plus_ne,(h.sub ht.integral).of_ne ht.minus_ne⟩

end Stem
end Twelve
end Runner
