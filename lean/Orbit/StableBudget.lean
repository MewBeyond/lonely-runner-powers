import Orbit.PStatement
import Orbit.LogValues

noncomputable section
open Finset
namespace Runner
namespace Rational

def unitCost (a : ℕ) (H T : ℝ) := H + a*Real.log T/2

lemma reserve {a : ℕ} {H T : ℝ} (hn : 0 ≤ H) (ht : 2 ≤ T) :
    (a:ℝ) ≤ 3*unitCost a H T := by
  have h := logTwoLo.trans_le (Real.log_le_log (by norm_num) ht)
  unfold unitCost
  nlinarith only [hn,mul_nonneg (Nat.cast_nonneg (α:=ℝ) a)
      (sub_nonneg.mpr (by linarith : 2/3 ≤ Real.log T))]

namespace Profile
variable {A : Profile} {F : Frame} {H : ℝ} {m : ℕ → ℕ}

def Short (A : Profile) (F : Frame) :=
  ∀ p ∈ A.I, F.height (A.α p) ≤ A.a/2*(Real.log A.T - Real.log 2)

structure Budget (A : Profile) (F : Frame) (H : ℝ) (m : ℕ → ℕ) : Prop where
  nonneg : 0 ≤ H
  markHeight : F.height mark ≤ H
  small : A.Short F
  divide : ∀ p ∈ A.I, (p:ℤ)^(m p) ∣ (A.α p).2
  exactMass : ∀ p ∈ A.I, A.T*A.w p = (m p+1-A.a:ℕ)*Real.log p

lemma weighted_height (hs : A.Short F) :
    ∑ p ∈ A.I, A.w p * F.height (A.α p) ≤
      A.weight * (A.a/2*(Real.log A.T-Real.log 2)) := by
  rw [weight,sum_mul]
  exact sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (hs p hp) (A.nonneg p hp)

lemma stable_estimate (hp : P) (hb : A.Budget F H m) (hs : A.Stable) :
    (A.a:ℝ)*Real.log 2/2*A.weight ≤ (A.a:ℝ)*unitCost A.a H A.T := by
  obtain ⟨J,f,hf,hc⟩ := hp A F hs
  have hg := hf.total hb.divide (fun p h => (hb.exactMass p h).le)
  have ht := total_scalar (a:=A.a) A.span (fun p h => (hf.2.2 p h).1)
  have hm := mul_le_mul_of_nonneg_left hb.markHeight A.mass_bounds.1
  have hw := weighted_height hb.small
  have ha := mul_le_mul_of_nonneg_right A.mass_bounds.2 hb.nonneg
  rw [Comparison,sum_sub_distrib] at hc
  unfold unitCost
  linarith only [hg,ht,hm,hw,ha,hc,real_credit A.a A.span]

lemma stable_weight (hp : P) (hb : A.Budget F H m) (hs : A.Stable) :
    A.weight ≤ 3*unitCost A.a H A.T := by
  have he := stable_estimate hp hb hs
  have ha : (0:ℝ) < A.a := by exact_mod_cast (show 0 < A.a from A.order)
  apply le_of_mul_le_mul_left _ ha
  linarith only [he,mul_nonneg (mul_nonneg ha.le A.weight_nn)
    (sub_nonneg.mpr (show 2/3 ≤ Real.log 2 by linarith only [logTwoLo]))]

end Profile
end Rational
end Runner
