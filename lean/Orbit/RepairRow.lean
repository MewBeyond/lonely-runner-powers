import Orbit.RepairPayment
import Orbit.DirectionBound

noncomputable section
open Finset
namespace Runner
namespace Sectors
open Rational Directions

variable {C E F h n Q i j : ℕ} {r Y : Line}

lemma signed_quotient {x : ℤ} {D : ℕ}
    (hp : 0 < D) (e : x.natAbs = n*D) :
    ∃ c : ℤ, c ≠ 0 ∧ c.natAbs = D ∧ x = n*c := by
  have hh : x.natAbs = (↑(n*D):ℤ).natAbs := e.trans (Int.natAbs_natCast _).symm
  rcases Int.natAbs_eq_natAbs_iff.mp hh with h|h
  · exact ⟨D,by omega,Int.natAbs_natCast _,h.trans (Nat.cast_mul ..)⟩
  exact ⟨-(D:ℤ),by omega,by simp,by rw [h,Nat.cast_mul,mul_neg]⟩

lemma repaired_row (he : 0 < E) (hc : 0 < C) (he' : E ≤ 2^j) (hc' : C ≤ 2^j)
    (ht : Thick h n) (hn : n*E = F*Q) (hJ : (pair r Y).natAbs = C*Q)
    (hi : F*size r ≤ 2^i) (hb : (2^i)^2 < 2*n) :
    Admits h (2^i) (2^j) Y (mult F r) := by
  have h₁ : (pair (mult F r) Y).natAbs = n*(E*C) := by
    rw [mult_pair,Int.natAbs_mul,Int.natAbs_natCast,hJ,← mul_assoc n,hn]
    ring
  obtain ⟨c,hp,heq,hc⟩ := signed_quotient (mul_pos he hc) h₁
  exact ⟨(mult_size ..).trans_le hi,n,c,ht,hb,hp,heq.trans_le
    (by rw [sq]; exact Nat.mul_le_mul he' hc'),hc⟩

end Sectors
end Runner
