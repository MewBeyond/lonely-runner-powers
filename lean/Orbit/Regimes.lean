import Orbit.CommonPeriod

noncomputable section
open Finset
namespace Runner
namespace Trio

variable {S : Finset ℕ} {k : ℕ}

def cubicBudget : ℕ := 2^26
def quarticBudget : ℕ := 2750

def cubicWorld (hs : PosSet S) (hn : S.card=k) (h : ValGap 3 S)
    (ht : 500000 ≤ bits k) (hk : 180*(cubicBudget:ℝ) ≤ bits k) (c : ℕ → ℝ) : World where
  S := S
  c := c
  k := k
  B := 2^60
  κ := cubicBudget
  L := multiplier (2^20) (2^60)
  speeds := hs
  size := hn
  many := ht
  budget := hk
  Bpos := by exact pow_pos (by decide) _
  Bcap := by norm_num [bp]
  Lpos := multiplier_pos ..
  Lcap := multiplier_allowance (initial_count _) rfl (by norm_num [cubicBudget])
  clear := fun _ hv _ hw hg => multiplier_dvd h hs (by norm_num) hv hw hg
  gap := h
  nearTail := by
    intro v hv
    have g := high_tail h hs hv (.inl rfl) (show 0 < 2^20 by decide)
      (show (0:ℝ) < ((2^60:ℕ):ℝ) by positivity)
    refine le_trans (mul_le_mul_of_nonneg_left g (mul_nonneg (by norm_num) level_pos.le)) ?_
    norm_num [level,collision,remainder]

def quarticWorld (hs : PosSet S) (hn : S.card=k) (h : ValGap 4 S)
    (ht : 500000 ≤ bits k) (c : ℕ → ℝ) : World where
  S := S
  c := c
  k := k
  B := 2^34
  κ := quarticBudget
  L := multiplier 362 (2^34)
  speeds := hs
  size := hn
  many := ht
  budget := by unfold quarticBudget;norm_num;linarith
  Bpos := by exact pow_pos (by decide) _
  Bcap := by norm_num [bp]
  Lpos := multiplier_pos ..
  Lcap := multiplier_allowance primes362.le rfl (by norm_num [quarticBudget])
  clear := fun _ hv _ hw hg => multiplier_dvd h hs (by norm_num) hv hw hg
  gap := h.weaken (by decide)
  nearTail := by
    intro v hv
    have g := high_tail h hs hv (.inr rfl) (show 0 < 362 by decide)
      (show (0:ℝ) < ((2^34:ℕ):ℝ) by positivity)
    refine le_trans (mul_le_mul_of_nonneg_left g (mul_nonneg (by norm_num) level_pos.le)) ?_
    norm_num [level,collision,remainder]

end Trio
end Runner
