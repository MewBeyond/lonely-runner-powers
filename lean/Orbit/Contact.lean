import Orbit.HeavyFlags

/-! The rational contact estimate. The mass on one exceptional flag
line and the stable case have to be treated separately. -/

noncomputable section
open Finset
namespace Runner
namespace Rational

def credit (a m p : ℕ) : ℝ := (m+1-a:ℕ)*Real.log p

/-- One chart suffices. A contact below a contributes zero. -/
theorem contact (hp : P) (F : Frame) {a : ℕ} {H T : ℝ} {I : Finset ℕ}
    {α : ℕ → Line} {m : ℕ → ℕ}
    (ha : 1 ≤ a) (ht : 2 ≤ T) (hn : 0 ≤ H) (hh : F.height mark ≤ H)
    (hi : ∀ p ∈ I, Nat.Prime p)
    (hu : ∀ p ∈ I, IsCoprime (α p).1 (α p).2)
    (hy : ∀ p ∈ I, (α p).2 ≠ 0)
    (hd : ∀ p ∈ I, (p:ℤ)^(m p) ∣ (α p).2)
    (hs : ∀ p ∈ I, F.height (α p) ≤ a/2*(Real.log T-Real.log 2)) :
    ∑ p ∈ I, credit a (m p) p ≤ 3*T*(H+a*Real.log T/2) := by
  have ht' : 0 < T := by linarith
  let A : Profile := ⟨I,α,fun p => credit a (m p) p / T,a,T,ha,ht,hi,hu,hy,
    fun p h => div_nonneg (mul_nonneg (by positivity) (Real.log_nonneg
      (by exact_mod_cast (hi p h).pos))) ht'.le⟩
  have hb : A.Budget F H m := by
    refine ⟨hn,hh,hs,hd,fun p _ => ?_⟩
    exact mul_div_cancel₀ (credit a (m p) p) ht'.ne'
  have h := mul_le_mul_of_nonneg_left (hb.weight_le hp) ht'.le
  have hw : A.weight = (∑ p ∈ I, credit a (m p) p) / T :=
    (sum_div _ _ _).symm
  rw [hw,mul_div_cancel₀ _ ht'.ne'] at h
  exact h.trans_eq (by change T*(3*unitCost a H T) = 3*T*unitCost a H T;ring)

end Rational
end Runner
