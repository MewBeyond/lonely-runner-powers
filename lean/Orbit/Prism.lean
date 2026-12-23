import Orbit.Base

noncomputable section
open Finset
namespace Runner
namespace Rational

/-- The local ring data used from P, lines 727–805, after Frobenius.
K represents A[1/p], O represents A. The value of ν at zero is immaterial. -/
structure Prism where
  K : Type
  [ring : CommRing K]
  [domain : IsDomain K]
  O : Subring K
  ξ : K
  ξ_mem : ξ ∈ O
  regular : ξ ≠ 0
  saturated : ∀ z, ξ*z ∈ O → z ∈ O
  F : Type
  [fieldF : Field F]
  ev : K →+* F
  kill : ev ξ = 0
  ν : F → ℝ
  positive : ∀ z ∈ O, ev z ≠ 0 → 0 ≤ ν (ev z)
  log_mul : ∀ x y, x ≠ 0 → y ≠ 0 → ν (x*y) = ν x+ν y

attribute [instance] Prism.ring Prism.domain Prism.fieldF

namespace Prism
variable {A : Prism}

/-- Z is a bracket of valuation x/2, with its divisibility by value
comparison against powers of the bracket p−ξ. -/
structure Bracket (A : Prism) (p : ℕ) (x : ℝ) (Z : A.K) : Prop where
  unit : IsCoprime A.ξ Z
  ev_ne : A.ev Z ≠ 0
  order : A.ν (A.ev Z) = x/2
  lift : ∀ n : ℕ, x ≤ n*Real.log p →
    ∃ v ∈ A.O, ((p:A.K)-A.ξ)^n = Z^2*v

/-- Divisibility by Z² with integral quotient, modulo the order a. -/
def Fits (A : Prism) (Z : A.K) (a : ℕ) (t : A.K) :=
  ∃ b ∈ A.O, A.ξ^a ∣ t-Z^2*b

variable {Z v w : A.K} {a p m : ℕ} {x : ℝ}

lemma Fits.zero (A : Prism) (Z : A.K) (a : ℕ) : A.Fits Z a 0 :=
  ⟨0,A.O.zero_mem,by rw [mul_zero,sub_zero];exact dvd_zero _⟩
lemma Fits.add (hv : A.Fits Z a v) (hw : A.Fits Z a w) : A.Fits Z a (v+w) := by
  obtain ⟨b,hb,gb⟩ := hv
  obtain ⟨c,hc,gc⟩ := hw
  refine ⟨b+c,A.O.add_mem hb hc,?_⟩
  convert dvd_add gb gc using 1
  ring

lemma Fits.times (hv : A.Fits Z a v) (hw : w ∈ A.O) : A.Fits Z a (v*w) := by
  obtain ⟨b,hb,gb⟩ := hv
  exact ⟨b*w,A.O.mul_mem hb hw,by rw [← mul_assoc,← sub_mul];exact dvd_mul_of_dvd_left gb _⟩

lemma Fits.pure (hv : v ∈ A.O) : A.Fits Z a (Z^2*v) := ⟨v,hv,by simp⟩

lemma Fits.trivial (hv : A.ξ^a ∣ v) : A.Fits Z a v := ⟨0,A.O.zero_mem,by simpa using hv⟩

lemma saturation (a : ℕ) (hv : A.ξ^a * v ∈ A.O) : v ∈ A.O := by
  induction a with
  | zero => simpa using hv
  | succ a ih =>
    rw [pow_succ',mul_assoc] at hv
    exact ih (A.saturated _ hv)

end Prism
end Rational
end Runner
