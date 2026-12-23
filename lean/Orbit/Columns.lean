import Orbit.SmallCounts
import Orbit.ShortCover

noncomputable section
open Finset
namespace Runner
open Mark
namespace Column
variable (q : Column)

def MainIneq (x : Mark → ℝ) :=
  20000*((∑ i ∈ six, x i)-1)+q.lin x ≤
   q.p*(excess (seenL x)+excess (seenR x))+q.s*excess (seenM x)+q.quad x

lemma nonnegCounts {x : Mark → ℝ} (hx : IntegralCounts x) (i : Mark) : 0 ≤ x i := by
  rcases hx i with ⟨n,h⟩
  rw [h];positivity

structure Certified (z : ℝ) : Prop where
  entries : ∀ i j, |q.Q i j| ≤ 250000
  above : q.quad (profileVec z) ≤ q.cap
  small : q.smallCheck = true
  large : ∀ x, IntegralCounts x → 6 ≤ ∑ i ∈ six, x i → q.MainIneq x
  cap_nn : 0 ≤ (q.cap:ℝ)
  size : 44000 ≤ q.weight
  endpoint : q.weight*(3/5-maxArea) + q.cap*((3/5)^2/2500) + 1/10000 ≤
    20000*(11*(3/5)/5-1)

lemma Certified.ineq {q : Column} {z : ℝ} (hc : q.Certified z) (x : Mark → ℝ)
    (hx : IntegralCounts x) : q.MainIneq x := by
  rcases lt_or_ge (∑ i ∈ six, x i) 6 with h|h
  · exact q.small hc.small x hx h
  exact hc.large x hx h

lemma Certified.estimate {q : Column} {z m a : ℝ} (hc : q.Certified z)
    (hm : 0 ≤ m) (hu : m ≤ 3/5)
    (h : 20000*(11*m/5-1) ≤ q.weight*(m-a)+
        q.quad (profileVec z)*(m^2/2500)+1/10000) : a ≤ maxArea := by
  have h1 := mul_le_mul hc.above
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ hm hu 2) (by norm_num : (0:ℝ) ≤ 2500))
    (by positivity) hc.cap_nn
  have h2 := mul_nonneg (sub_nonneg.mpr hc.size) (sub_nonneg.mpr hu)
  apply le_of_mul_le_mul_left _ (show 0 < q.weight by linarith only [hc.size])
  linarith only [hc.endpoint,h,h1,h2]

end Column
end Runner
