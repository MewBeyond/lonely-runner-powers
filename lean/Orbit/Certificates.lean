import Orbit.Column1
import Orbit.Column2
import Orbit.Column3

/-! Collect the pointwise column bounds before applying the quadratic
estimate to averaged counts. Entries are checked by rational arithmetic. -/

noncomputable section
open Finset
namespace Runner
open Column

theorem certificates {z : ℝ} (hz : 0 ≤ z) (hu : z ≤ 20) : ∃ q : Column, q.Certified z := by
  rcases le_total z 3 with h|h
  · exact ⟨col₁,certified₁ hz h⟩
  rcases le_total z 9 with g|g
  · exact ⟨col₂,certified₂ h g⟩
  exact ⟨col₃,certified₃ g hu⟩

end Runner
