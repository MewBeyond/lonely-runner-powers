import Orbit.FlagLattice

noncomputable section
open Finset
namespace Runner
namespace Rational.Profile
variable (A : Profile)

/-- Total weighted mass at a rational line, twice, with the contribution
of the single mark included. -/
def EveryLine : Prop :=
  ∀ x : Line, x ≠ 0 →
    2*((if wedge mark x=0 then A.mass else 0) +
      ∑ p ∈ A.I.filter (fun p => wedge (A.α p) x = 0), A.w p) ≤ A.mass + A.weight

lemma collinear {x y z : Line} (hx : x ≠ 0) (hy : wedge y x = 0)
    (hz : wedge z x = 0) : wedge y z = 0 := by
  have u : wedge y z * x.1 = 0 := by
    simp only [wedge] at *
    linear_combination z.1*hy - y.1*hz
  have v : wedge y z * x.2 = 0 := by
    simp only [wedge] at *
    linear_combination z.2*hy - y.2*hz
  by_contra h
  exact hx (Prod.ext ((mul_eq_zero.mp u).resolve_left h) ((mul_eq_zero.mp v).resolve_left h))

lemma Stable.every {A : Profile} (h : A.Stable) : A.EveryLine := by
  intro x hx
  let Q := A.I.filter (fun p => wedge (A.α p) x = 0)
  change 2*((if wedge mark x=0 then A.mass else 0)+∑ p ∈ Q, A.w p) ≤ _
  rcases Q.eq_empty_or_nonempty with e|⟨p,hp⟩
  · rw [e,sum_empty,add_zero]
    split
    · linarith [h.1]
    · linarith [A.mass_bounds.1,A.weight_nn]
  obtain ⟨hp',pa⟩ := mem_filter.mp hp
  have e : wedge mark x ≠ 0 := by
    intro g
    exact A.distinct p hp' (by simpa [wedge,mark] using collinear hx g pa)
  rw [if_neg e,zero_add]
  have s : Q ⊆ A.tagged p := by
    intro q hq
    obtain ⟨hq',qa⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨hq',collinear hx qa pa⟩
  exact le_trans (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg s
    (fun q hq _ => A.nonneg q (mem_filter.mp hq).1)) (by norm_num)) (h.2 p hp')

def first (p : ℕ) : Line := if p ∈ A.I then A.α p else (0,1)
def rate (p : ℕ) : ℝ := if p ∈ A.I then A.w p else 0

lemma exists_second : ∃ β : ℕ → Line, ∀ p, wedge (A.first p) (β p) = 1 := by
  have each (p : ℕ) : ∃ y : Line, wedge (A.first p) y = 1 := by
    unfold first
    split
    next h => exact completeFlag (A.prim p h)
    · exact ⟨(-1,0),by norm_num [wedge]⟩
  choose β e using each
  exact ⟨β,e⟩

end Rational.Profile
end Runner
