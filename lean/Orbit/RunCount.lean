import Orbit.NormalizedRun
import Orbit.DirectionBound
import Orbit.ThickCount

noncomputable section
open Finset
namespace Runner
namespace Graphs
open Rational Directions

variable {I J : Finset ℕ} {u : ℕ}

namespace Run

variable (R : Run 3 (2^u) I)

def term (i : ℕ) := R.X + R.point i * R.Y

lemma inj_term : Set.InjOn R.term ↑I := by
  intro i hi j hj e
  have hY := R.slope
  exact R.inj hi hj (Nat.mul_right_cancel hY (add_left_cancel e))

lemma small_terms (h : J ⊆ I) (hs : ∀ i ∈ J, ¬ (2^u)^2 < 2*R.term i) :
    (J.card:ℝ) ≤ 2^26*(u+2)^2*bp (2*u/3) := by
  rw [← card_image_of_injOn (R.inj_term.mono (show (↑J:Set ℕ) ⊆ ↑I from h))]
  apply thick_small
  · intro n hn
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
    exact R.high i (h hi)
  · intro n hn
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
    have := hs i hi
    omega

lemma big_terms (hp : Rational.P) (h : J ⊆ I) (hs : ∀ i ∈ J, (2^u)^2 < 2*R.term i) :
    (J.card:ℝ) ≤ 2^26*(u+2)^2*bp (2*u/3) := by
  let p : Line := (R.X,R.Y)
  have hv : prim p := R.cop.isCoprime
  let a : ℕ → Line := fun i => (1,R.point i)
  have hs' (i) (hi : i ∈ J) : Admits 3 (2^u) (2^u) p (a i) := by
    refine ⟨?_,R.term i,1,R.high i (h hi),hs i hi,one_ne_zero,?_,?_⟩
    · simp only [a,size,Int.natAbs_one,Int.natAbs_natCast]
      exact max_le (by exact Nat.one_le_pow _ _ (by decide)) (R.small _ (h hi)).le
    · simp only [Int.natAbs_one]; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
    · simp [a,p,pair,term]
  have ha : Separate J a := by
    intro i hi j hj e
    simp only [a,wedge,one_mul,mul_one,sub_eq_zero,Nat.cast_inj] at e
    exact R.inj (h hi) (h hj) e.symm
  simpa only [Nat.cast_ofNat] using
    count hp (h:=3) le_rfl (by decide) (le_refl u) hv a hs' ha

lemma count_all (hp : Rational.P) (runData : Run 3 (2^u) I) :
    (I.card:ℝ) ≤ 2^27*(u+2)^2*bp (2*u/3) := by
  have hc := card_cases (I:=I) (fun i => (2^u)^2 < 2*runData.term i)
    (fun _ => runData.big_terms hp) (fun _ => runData.small_terms)
  linarith only [hc]

end Run
end Graphs
end Runner
