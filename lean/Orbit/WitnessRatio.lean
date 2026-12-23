import Orbit.LineWitness

noncomputable section
open Finset
namespace Runner
namespace Sectors
open Rational

variable {d c z Z h j v w : ℕ}

lemma unique_ratio (hd : 0 < d) (hz : 0 < z)
    (hg : Nat.Coprime d c) (h : d*Z=c*z) :
    red z Z=d ∧ red Z z=c := by
  have he : d ∣ z := hg.dvd_of_dvd_mul_left ⟨Z,h.symm⟩
  obtain ⟨m,rfl⟩ := he
  have hm := Nat.pos_of_mul_pos_left hz
  have h₁ : Z = c*m := Nat.eq_of_mul_eq_mul_left hd (h.trans (by ring))
  subst Z
  rw [red,red,Nat.gcd_mul_right,Nat.gcd_mul_right,hg.gcd_eq_one,hg.symm.gcd_eq_one,
    one_mul,Nat.mul_div_cancel _ hm,Nat.mul_div_cancel _ hm]
  exact ⟨rfl,rfl⟩

namespace Witness
variable (W : Witness h j v w z)

lemma scale_cap : W.d ≤ 2^j :=
  (Nat.le_mul_of_pos_right _ W.nonzero).trans W.left

lemma center_pos (hz : 0 < z) : 0 < center v w W.r :=
  Nat.pos_of_mul_pos_left (W.equal.symm ▸ mul_pos W.cpos hz : 0 < W.d*center v w W.r)

lemma ratio (hz : 0 < z) :
    red z (center v w W.r) = W.d ∧ red (center v w W.r) z = W.c :=
  unique_ratio W.dpos hz W.cop W.equal

lemma reduce (hv : 0 < v) :
    W.d*(pair W.r (base v w)).natAbs * red (v.gcd w) z = W.c*red z (v.gcd w) := by
  have hp := Nat.gcd_pos_of_pos_left w hv
  have e := W.equal
  rw [center_scaled] at e
  apply Nat.mul_right_cancel (Nat.gcd_pos_of_pos_left z hp)
  rw [mul_assoc,mul_assoc _ (red z _),red_mul,red_mul',← e]
  ring

lemma parts (hv : 0 < v) (hz : 0 < z) :
    ∃ C Q, 0 < C ∧ 0 < Q ∧
      W.c=red (v.gcd w) z*C ∧ red z (v.gcd w)=W.d*Q ∧
      (pair W.r (base v w)).natAbs=C*Q := by
  have hp := Nat.gcd_pos_of_pos_left w hv
  have e := W.reduce hv
  have hc : red (v.gcd w) z ∣ W.c :=
    (red_cop hp z).dvd_of_dvd_mul_right (e ▸ dvd_mul_left ..)
  have hq : W.d ∣ red z (v.gcd w) :=
    W.cop.dvd_of_dvd_mul_left (e ▸ dvd_mul_of_dvd_left (dvd_mul_right ..) _)
  obtain ⟨C,ec⟩ := hc
  obtain ⟨Q,eq⟩ := hq
  refine ⟨C,Q,Nat.pos_of_mul_pos_left (ec ▸ W.cpos),
    Nat.pos_of_mul_pos_left (eq ▸ red_pos hz _),ec,eq,?_⟩
  apply Nat.eq_of_mul_eq_mul_left W.dpos
  apply Nat.mul_right_cancel (red_pos hp z)
  rw [e,ec,eq]
  ring

end Witness
end Sectors
end Runner
