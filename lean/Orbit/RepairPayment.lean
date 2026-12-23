import Orbit.RepairSize

noncomputable section
open Finset
namespace Runner
namespace Sectors

variable {d c i F s j h : ℕ}

lemma product_scale (hu : d*s ≤ 2^j) (hc : c ≤ 2^j) (hi : 2^i < 2*(F*s)) :
    (↑(d*c):ℝ) ≤ bp (1+2*j-i)*F := by
  have h₁ : d*c*2^i ≤ 2*(2^j)^2*F := by
    calc
      _ ≤ d*c*(2*(F*s)) := Nat.mul_le_mul_left _ hi.le
      _ = 2*(d*s)*c*F := by ring
      _ ≤ 2*2^j*2^j*F := by gcongr
      _ = _ := by ring
  rw [bp_sub,div_mul_eq_mul_div,le_div_iff₀ (bp_pos _)]
  rw [bp_add,bp_one,show bp (2*(j:ℝ))=bp j^2 by rw [bp_pow];push_cast;ring_nf,← bp_cast,← bp_cast]
  exact_mod_cast h₁

lemma repair_fund (hr : Repairable h d F) (hu : d*s ≤ 2^j) (hc : c ≤ 2^j)
    (hi : 2^i < 2*(F*s)) (ht : bp (2*discount h j) ≤ res h c) :
    Funded h (1+2*j-i-discount h j) d c := by
  apply fund hr (by decide : 0 < 1)
  · rwa [mul_one]
  rw [mul_one]
  exact product_scale hu hc hi

end Sectors
end Runner
