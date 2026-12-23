import Orbit.InitialPositions
import Orbit.SpectralTransfer

/-! Assemble the estimates for independent rows and for multiples of a
single primitive row before invoking the analytic transfer. -/

noncomputable section
open Finset
namespace Runner
namespace Trio
variable {S : Finset ℕ} {k : ℕ}

lemma since_big (hn : S.card = k) (ht : 500000≤bits k) :
    (S.card:ℝ) = bp (bits k) := by
  have hp : 0 < k := by
    by_contra! e
    have : k=0 := by omega
    rw [this] at ht
    norm_num [bits] at ht
  rw [hn,bp_bits (Nat.cast_pos.mpr hp)]

lemma count_transfer₃ (hs : PosSet S) (hn : S.card=k) (h : ValGap 3 S)
    (ht : (2:ℝ)^40 ≤ bits k) (small : FixedBound S) (large : LargeLines S start₃ (1/256))
    (c : ℕ → ℝ) : 1/1000 < survival k S c (13/6) := by
  have ht' : 500000 ≤ bits k := by norm_num at ht;linarith
  have hk : 180*(cubicBudget:ℝ) ≤ bits k := by norm_num [cubicBudget] at *;linarith
  have e := since_big hn ht'
  apply transfer_three hs hn h ht' hk _ c
  exact few_relations hs hn ht' hk (heights₃ hs h e (by norm_num at ht;linarith))
    (small.small e) large le_rfl (by norm_num) (by norm_num [cubicBudget,start₃])

lemma count_transfer₄ (hs : PosSet S) (hn : S.card=k) (h : ValGap 4 S)
    (ht : 500000 ≤ bits k) (small : HeightBound S) (large : LargeLines S start₄ (1/5))
    (c : ℕ → ℝ) : 1/1000 < survival k S c (13/6) := by
  have e := since_big hn ht
  apply transfer_four hs hn h ht _ c
  exact few_relations hs hn ht (by unfold quarticBudget;norm_num;linarith)
    (heights₄ hs h e (by linarith)) (small.small hs h e ht) large (by norm_num)
    (by norm_num) (by norm_num [quarticBudget,start₄])

end Trio
end Runner
