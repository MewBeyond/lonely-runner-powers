import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Combinatorics.Additive.Energy
import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Finset.Order
import Mathlib.Data.Finset.Pi
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Slice
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Coprime
import Mathlib.Data.ZMod.Units
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.NumberTheory.ArithmeticFunction
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.Bound
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Group
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.ModCases
import Mathlib.Tactic.MoveAdd
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.Peel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import Mathlib.Topology.Algebra.InfiniteSum.Real

noncomputable section
open Finset
namespace Runner

/-- The homogeneous weight used on the vertex simplex. -/
def wt (x : ℝ) := x ^ (3/4:ℝ)

lemma wt_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ wt x :=
  Real.rpow_nonneg hx _

lemma wt_pos {x : ℝ} (hx : 0 < x) : 0 < wt x :=
  Real.rpow_pos_of_pos hx _

@[simp] lemma wt_zero : wt 0 = 0 := Real.zero_rpow (by norm_num)
@[simp] lemma wt_one : wt 1 = 1 := Real.one_rpow _

lemma wt_mul {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : wt (x*y) = wt x * wt y :=
  Real.mul_rpow hx hy

lemma wt_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : wt x ≤ wt y :=
  Real.rpow_le_rpow hx hxy (by norm_num)

lemma wt_four {x : ℝ} (hx : 0 ≤ x) : wt x ^ 4 = x ^ 3 := by
  unfold wt
  rw [← Real.rpow_mul_natCast hx]
  norm_num

lemma wt_four' {x : ℝ} (hx : 0 ≤ x) : wt (x ^ 4) = x ^ 3 := by
  unfold wt
  rw [← Real.rpow_natCast_mul hx]
  norm_num

lemma wt_root {x : ℝ} (hx : 0 ≤ x) : wt x = (x ^ (1/4:ℝ)) ^ 3 := by
  unfold wt
  rw [← Real.rpow_mul_natCast hx]
  norm_num

lemma root4 {x : ℝ} (hx : 0 ≤ x) : (x ^ (1/4:ℝ)) ^ 4 = x := by
  rw [← Real.rpow_mul_natCast hx]
  norm_num

lemma wt_bound {x y : ℝ} (hx : 0 ≤ x) (h : x ^ 3 ≤ y ^ 4)
    (hy : 0 ≤ y) : wt x ≤ y := by
  exact le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) hy ((wt_four hx).trans_le h)

lemma wt_scale {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    wt y * wt (x / y) = wt x := by
  rw [← wt_mul hy.le (div_nonneg hx hy.le), mul_div_cancel₀ _ hy.ne']

lemma wt_tangent {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    4 * wt x * y ≤ 3 * x + y^4 ∧
      (4 * wt x * y = 3 * x + y^4 → wt x * y = x ∧ y^4 = x) := by
  let u := x^(1/4:ℝ)
  have hu : 0 ≤ u := Real.rpow_nonneg hx _
  have h : u^4 = x := root4 hx
  rw [wt_root hx]
  change 4 * u^3 * y ≤ _ ∧ (4 * u^3 * y = _ → u^3 * y = _ ∧ _)
  rw [← h]
  have e : 3*u^4+y^4-4*u^3*y = (u-y)^2*(2*u^2+(u+y)^2) := by ring
  refine ⟨sub_nonneg.mp (e.symm ▸ show 0 ≤ (u-y)^2*(2*u^2+(u+y)^2) by positivity), ?_⟩
  intro eq
  have : u = y := by
    by_contra b
    have p : 0 < (u-y)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr b)
    have r : 0 < 2*u^2+(u+y)^2 := by nlinarith [mul_nonneg hu hy]
    exact (mul_pos p r).ne' (by linarith)
  rw [this]
  constructor <;> ring

lemma wt_small {x : ℝ} (hx : 0 ≤ x) (h : x ≤ wt x) : x ≤ 1 := by
  linarith [(wt_tangent hx zero_le_one).1]

lemma wt_schwarz {ι : Type*} {s : Finset ι} {x y : ι → ℝ}
    (hx : ∀ i ∈ s, 0 ≤ x i) (hy : ∀ i ∈ s, 0 ≤ y i) :
    (∑ i ∈ s, wt (x i) * y i)^4 ≤ (∑ i ∈ s, x i)^3 * ∑ i ∈ s, y i^4 := by
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg s
    (show (4/3:ℝ).HolderConjugate 4 from by
      exact Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩)
    (fun i hi => wt_nonneg (hx i hi)) hy
  have a : (∑ i ∈ s, wt (x i) ^ (4/3:ℝ)) = ∑ i ∈ s, x i := by
    apply sum_congr rfl
    intro i hi
    unfold wt
    rw [← Real.rpow_mul (hx i hi)]
    norm_num
  rw [a, show (1/(4/3):ℝ) = 3/4 by norm_num] at h
  norm_cast at h
  have xs := sum_nonneg hx
  have ys : 0 ≤ ∑ i ∈ s, y i^4 := sum_nonneg fun _ _ => by positivity
  have r := pow_le_pow_left₀ (sum_nonneg fun i hi => mul_nonneg (wt_nonneg (hx i hi)) (hy i hi)) h 4
  rw [mul_pow, root4 ys] at r
  rw [← wt_four xs]
  exact r

end Runner
