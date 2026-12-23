import Orbit.SingleMark

noncomputable section
open Finset
namespace Runner
namespace Rational

abbrev Table := ℕ → ℕ → ℝ → ℝ

/-- Use the order of increasing slot, then increasing layer. For each
prefix the pivot is continuous as a function of the shift x=p^s u w.
Only attainment of a nonzero reading at rational shifts is retained. -/
def Pivots (p a : ℕ) (T : ℝ) (α β : Line) (f : Table) :=
  ∃ D : WittData p, ∀ s ∈ range (⌊T⌋₊+1), ∀ j ∈ range a,
    Continuous (f s j) ∧ (1 < cut p s T →
      ∀ q : ℚ, 0 ≤ (q:ℝ)*Real.log p →
        D.Column α β a j ((q:ℝ)*Real.log p) (f s j ((q:ℝ)*Real.log p)))

def shifted (p : ℕ) (w : ℝ) (f : Table) : Table :=
  fun s j u => f s j ((p:ℝ)^s*u*w)

lemma Pivots.reads {p a : ℕ} {T : ℝ} {α β : Line} {f : Table}
    (h : Pivots p a T α β f) (e : wedge α β = 1) (w : ℝ) :
    Reads p a T α.2 w (shifted p w f) := by
  intro s hs j hj
  obtain ⟨D,hD⟩ := h
  obtain ⟨hc,hr⟩ := hD s hs j hj
  constructor
  · have hv : ContinuousOn (fun u => shifted p w f s j u / u^2) (Set.Icc 1 (cut p s T)) := by
      refine ContinuousOn.div ?_ (by fun_prop) ?_
      · apply Continuous.continuousOn
        unfold shifted
        exact hc.comp (by fun_prop : Continuous fun u : ℝ => (p:ℝ)^s*u*w)
      · intro u hu
        exact pow_ne_zero _ (ne_of_gt (lt_of_lt_of_le zero_lt_one hu.1))
    exact hv.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  · intro u hu
    exact ⟨f s j,hc,rfl,fun q hq _ => D.reading e (hr (lt_trans hu.1 hu.2) q hq)⟩

end Rational
end Runner
