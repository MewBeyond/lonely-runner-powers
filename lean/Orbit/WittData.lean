import Orbit.PStatement

noncomputable section
open Finset
namespace Runner
namespace Rational

/-- A record of the ring facts used at one rational place in P,
Section 2.1. The valuation takes ordinary logarithmic values. Only
nonzero values are queried. The submonoid represents the nonzero
brackets of nonnegative valuation. -/
structure WittData (p : ℕ) where
  K : Type
  [ring : CommRing K]
  [domain : IsDomain K]
  O : Subring K
  F : Type
  [fieldF : Field F]
  ξ : K
  θ : K →+* F
  onto : Function.Surjective θ
  regular : ξ ≠ 0
  integral : ξ ∈ O
  kernel : ∀ z : K, θ z = 0 ↔ ξ ∣ z
  kerInt : ∀ z ∈ O, θ z = 0 → ∃ b ∈ O, z = ξ*b
  ν : F → ℝ
  positive : ∀ z ∈ O, θ z ≠ 0 → 0 ≤ ν (θ z)
  log_mul : ∀ x y, x ≠ 0 → y ≠ 0 → ν (x*y) = ν x+ν y
  brackets : Submonoid K
  nz : ∀ z ∈ brackets, θ z ≠ 0
  order : ∀ x ∈ brackets, ∀ y ∈ brackets,
    ν (θ x) ≤ ν (θ y) → ∃ r ∈ O, y = x*r
  at_p : (p:K)-ξ ∈ brackets
  normalize : ν (θ (p:K)) = Real.log p

attribute [instance] WittData.ring WittData.domain WittData.fieldF

namespace WittData
variable {p : ℕ} (D : WittData p)

lemma kill : D.θ D.ξ = 0 := (D.kernel _).mpr dvd_rfl

lemma sat (z : D.K) (h : D.ξ*z ∈ D.O) : z ∈ D.O := by
  have e : D.θ (D.ξ*z) = 0 := by rw [map_mul,D.kill,zero_mul]
  obtain ⟨b,hb,hz⟩ := D.kerInt _ h e
  rwa [mul_left_cancel₀ D.regular hz]

def prism : Prism where
  K := D.K
  O := D.O
  ξ := D.ξ
  ξ_mem := D.integral
  regular := D.regular
  saturated := D.sat
  F := D.F
  ev := D.θ
  kill := D.kill
  ν := D.ν
  positive := D.positive
  log_mul := D.log_mul

lemma unit {Z : D.K} (hz : Z ∈ D.brackets) : IsCoprime D.ξ Z := by
  obtain ⟨w,hw⟩ := D.onto (D.θ Z)⁻¹
  have h : D.θ (1-w*Z) = 0 := by rw [map_sub,map_one,map_mul,hw,inv_mul_cancel₀
    (D.nz Z hz),sub_self]
  obtain ⟨v,hv⟩ := (D.kernel _).mp h
  exact ⟨v,w,by rw [mul_comm v,← hv,sub_add_cancel]⟩

end WittData
end Rational
end Runner
