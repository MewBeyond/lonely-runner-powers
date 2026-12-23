import Orbit.Overestimates
import Orbit.BonusControl
import Orbit.TwoWitnesses
import Orbit.Regimes

/-! At this stage the only combinatorial input still needed is a bound
on signed relation rows, with their multiplicities. Both gap cases
use the same cubic minorant. -/

noncomputable section
open Finset
namespace Runner
namespace Trio

/-- The two-time argument needs no arithmetic comparison. -/
theorem World.transfer (A : World) (hB : 1024 ≤ A.B) (hr : FewRows A.S A.R A.K A.k) :
    1/1000 < A.proportion := by
  rcases A.select_or_done with h|⟨s,hs⟩
  · exact h
  obtain ⟨U,hU⟩ := envelopes hB s
  exact moment_transfer (m:=A.raw s) (A.observed s) (read (A.empty_read s).ok)
    (A.empty_bound s) hs (A.raw_bound s false) (A.raw_bound s true)
    (A.means_le s) (A.far_lower s) (A.bonus_control s) hU.upper₂ (hU.upper₃ hr)

variable {S : Finset ℕ} {k : ℕ}

theorem transfer_three (hs : PosSet S) (hn : S.card = k) (h : ValGap 3 S)
    (ht : 500000 ≤ bits k) (hk : 180*(cubicBudget:ℝ) ≤ bits k)
    (hr : FewRows S (middleHeight k) (freqLimit cubicBudget k) k)
    (c : ℕ → ℝ) :
    1/1000 < survival k S c (13/6) :=
  (cubicWorld hs hn h ht hk c).transfer (show 1024 ≤ (2:ℕ)^60 by norm_num) hr

theorem transfer_four (hs : PosSet S) (hn : S.card = k) (h : ValGap 4 S)
    (ht : 500000 ≤ bits k)
    (hr : FewRows S (middleHeight k) (freqLimit quarticBudget k) k)
    (c : ℕ → ℝ) :
    1/1000 < survival k S c (13/6) :=
  (quarticWorld hs hn h ht c).transfer (show 1024 ≤ (2:ℕ)^34 by norm_num) hr

end Trio
end Runner
