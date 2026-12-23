import Orbit.PlaceWeights

noncomputable section
open Finset
namespace Runner
namespace Twelve

/-- O on the X cover of a positive rational sum. The targets are
γ = .10729 v(A). This retains the weighted comparison before
cancelling γ. For the two missing orders the only local rate input
is the zero-weight test on a single affine chart at a time. -/
def OInput : Prop :=
  ∀ A B C : ℕ, SumData A B C →
    ∃ (Z : ℝ) (f : ℕ → Places), MeanRoot A B C Z ∧
      (∀ p ∈ Inputs A B C, ∀ v ∈ (f p).sites,
        let m := ord p (A*(B*C))
        if m=1 ∨ m=2 then LowFibre p B C ((f p).g v)
        else highRate p (ord p A) m ((f p).g v)) ∧
      ∑ p ∈ Inputs A B C, (f p).target (G*ord p A)*Real.log p <
        Real.log A/12 + Real.log Z/2 + Real.log 3/4 - 31891/100000 +
          ∑ p ∈ Inputs A B C, (f p).loss (G*ord p A)*Real.log p

theorem OInput.specialize (h : OInput) : O := by
  intro A B C ha
  obtain ⟨Z,f,hz,hf,e⟩ := h A B C ha
  refine ⟨Z,fun p => (f p).avg,hz,?_,?_⟩
  · intro p hp
    obtain ⟨v,hv,hg⟩ := (f p).best
    specialize hf p hp v hv
    unfold Available
    by_cases hl : ord p (A*(B*C))=1 ∨ ord p (A*(B*C))=2
    · simp only [hl,↓reduceIte] at hf ⊢
      obtain ⟨D,t,x,y,w,z,g⟩ := hf
      exact LowFibre.test ha ⟨D,t,x,y,w,z,g.trans hg⟩
    · simp only [hl,↓reduceIte] at hf ⊢
      exact hf.transfer hg
  · rw [← sub_lt_iff_lt_add,← sum_sub_distrib] at e
    simpa only [← sub_mul,Places.cancel] using e

end Twelve
end Runner
