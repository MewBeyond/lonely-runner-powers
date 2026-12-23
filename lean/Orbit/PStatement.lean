import Orbit.RowGeometry

noncomputable section
open Finset
namespace Runner
namespace Rational

/-- A single rational mark distinct from every active flag, with a constant
order on [1,T). Coprimality of the two coordinates permits a completion
of determinant +1. The basis off I can start with (0,1). -/
structure Profile where
  I : Finset ℕ
  α : ℕ → Line
  w : ℕ → ℝ
  a : ℕ
  T : ℝ
  order : 1 ≤ a
  span : 2 ≤ T
  prime : ∀ p ∈ I, Nat.Prime p
  prim : ∀ p ∈ I, IsCoprime (α p).1 (α p).2
  distinct : ∀ p ∈ I, (α p).2 ≠ 0
  nonneg : ∀ p ∈ I, 0 ≤ w p

namespace Profile
variable (A : Profile)

def tagged (p : ℕ) := A.I.filter fun q => wedge (A.α q) (A.α p) = 0
def mass := (A.a:ℝ)*(1-1/A.T)
def weight := ∑ p ∈ A.I, A.w p
def Stable : Prop :=
  A.mass ≤ A.weight ∧
    ∀ p ∈ A.I, 2*(∑ q ∈ A.tagged p, A.w q) ≤ A.mass + A.weight

def Flags (J : Finset ℕ) (f : ℕ → ℕ → ℕ → ℝ → ℝ) : Prop :=
  A.I ⊆ J ∧ (∀ p, Nat.Prime p → (p:ℝ) ≤ A.T → p ∈ J) ∧
  ∀ p ∈ J, Nat.Prime p ∧
    Reads p A.a A.T (if p ∈ A.I then (A.α p).2 else 1)
      (if p ∈ A.I then A.w p else 0) (f p)

def Comparison (F : Frame) (J : Finset ℕ) (f : ℕ → ℕ → ℕ → ℝ → ℝ) : Prop :=
  (∑ p ∈ J, (gain p A.a A.T (f p) - scalar p A.a A.T)) -
    (∑ p ∈ A.I, A.w p * F.height (A.α p)) ≤
    A.mass * F.height mark + (arch A.a A.T + reflection A.a A.T)/2

end Profile

/-- Rational specialization of P, Theorem 2.1 and Lemma 2.2.
Only necessary conditions on the pivot readings are retained. -/
def P : Prop :=
  ∀ (A : Profile) (F : Frame), A.Stable →
    ∃ (J : Finset ℕ) (f : ℕ → ℕ → ℕ → ℝ → ℝ), A.Flags J f ∧ A.Comparison F J f

namespace Profile
variable {A : Profile} {J : Finset ℕ} {f : ℕ → ℕ → ℕ → ℝ → ℝ}

lemma mass_bounds (A : Profile) : 0 ≤ A.mass ∧ A.mass ≤ A.a := by
  have ht := A.span
  have h₁ : 0 < 1/A.T := by exact div_pos one_pos (by linarith)
  have h₂ : 1/A.T ≤ 1 := by rw [div_le_iff₀ (by linarith : 0 < A.T)];linarith
  rw [mass]
  exact ⟨mul_nonneg (by positivity) (by linarith),
    mul_le_of_le_one_right (by positivity) (by linarith)⟩

lemma weight_nn (A : Profile) : 0 ≤ A.weight := sum_nonneg A.nonneg

lemma Flags.beyond (h : A.Flags J f) (p : ℕ) (hp : p ∈ J) (hi : p ∉ A.I) :
    0 ≤ gain p A.a A.T (f p) := by
  obtain ⟨hr,hf⟩ := h.2.2 p hp
  rw [if_neg hi,if_neg hi] at hf
  simpa using hf.floor_gain hr A.span le_rfl (m:=0) (by simp)
    (by rw [mul_zero]; exact mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast hr.pos)))

lemma Flags.total {m : ℕ → ℕ} (h : A.Flags J f)
    (hd : ∀ p ∈ A.I, (p:ℤ)^(m p) ∣ (A.α p).2)
    (hg : ∀ p ∈ A.I, A.T*A.w p ≤ (m p+1-A.a:ℕ)*Real.log p) :
    (A.a:ℝ)*Real.log A.T/2 * A.weight ≤ ∑ p ∈ J, gain p A.a A.T (f p) := by
  rw [weight,mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg h.1 h.beyond)
  apply sum_le_sum
  intro p hp
  obtain ⟨hr,hf⟩ := h.2.2 p (h.1 hp)
  rw [if_pos hp,if_pos hp] at hf
  convert hf.floor_gain hr A.span (A.nonneg p hp) (hd p hp) (hg p hp) using 1
  ring

end Profile
end Rational
end Runner
