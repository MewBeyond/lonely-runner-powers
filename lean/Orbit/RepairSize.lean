import Orbit.RepairFactors
import Orbit.DirectRatio

noncomputable section
open Finset
namespace Runner
namespace Sectors

variable {E F n h Q d j i s : ℕ}

lemma repair_large (hf : 0 < F)
    (hm : E*F ≤ d) (hn : n*E=F*Q) (hs : d*s ≤ 2^j)
    (hb : 2*(2^j)^2 < d*Q) :
    2*(F*s)^2 < n := by
  have ht : d*(F*s)^2*E ≤ (2^j)^2*F := by
    calc
      _ = d*s^2*(E*F)*F := by ring
      _ ≤ d*s^2*d*F := by gcongr
      _ = (d*s)^2*F := by ring
      _ ≤ _ := by gcongr
  apply Nat.lt_of_mul_lt_mul_right (a:=E)
  apply Nat.lt_of_mul_lt_mul_left (a:=d)
  calc
    _ = 2*(d*(F*s)^2*E) := by ring
    _ ≤ 2*((2^j)^2*F) := Nat.mul_le_mul_left 2 ht
    _ < d*Q*F := by rw [← mul_assoc];exact Nat.mul_lt_mul_of_pos_right hb hf
    _ = d*(n*E) := by rw [hn];ring

lemma dyadic_size (hp : 0 < s) (hc : s ≤ 2^j) :
    ∃ i ∈ range (j+1), s ≤ 2^i ∧ 2^i < 2*s := by
  obtain ⟨i,_,h₁,h₂⟩ := Trio.below_double s hp
  have hk : 2^i < 2^(j+1) := by rw [pow_succ'];exact h₂.trans_le (Nat.mul_le_mul_left 2 hc)
  exact ⟨i,mem_range.mpr ((pow_lt_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp hk),h₁,h₂⟩

lemma dyadic_large (hp : 2^i < 2*s) (hc : 2*s^2 < n) :
    (2^i)^2 < 2*n := by
  have hh := pow_le_pow_left₀ (Nat.zero_le _) hp.le 2
  linarith

end Sectors
end Runner
