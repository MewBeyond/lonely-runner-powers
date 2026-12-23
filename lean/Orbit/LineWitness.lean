import Orbit.CentersOfLines

noncomputable section
open Finset
namespace Runner
namespace Sectors
open Trio Rational

/-- A relation with its first two coefficients divided by their gcd. -/
structure Witness (h j v w z : ℕ) where
  r : Line
  d : ℕ
  c : ℕ
  dpos : 0 < d
  cpos : 0 < c
  nonzero : 0 < size r
  cop : Nat.Coprime d c
  reduced : prim r
  left : d * size r ≤ 2^j
  right : c ≤ 2^j
  equal : d * center v w r = c*z
  credit : bp (2*discount h j) ≤ res h c

variable {h j v w z : ℕ} {q : Trio.Row}

lemma witness_exists (hb : length₃ q ≤ 2^j) (hf : full q)
    (hp : content q=1) (he : dot (v,w,z) q=0)
    (hc : bp (2*discount h j) ≤ res h q.2.2.natAbs) :
    Nonempty (Witness h j v w z) := by
  let x : Line := (q.1,q.2.1)
  have hg : x ≠ 0 := fun e => hf.1 (congrArg Prod.fst e)
  have hl : divisor x * size (normRow x) ≤ 2^j := by
    rw [← mult_size,row_again]
    exact max_le ((coord_length q Trio.Slot.x).trans hb) ((coord_length q Trio.Slot.y).trans hb)
  have hz : normRow x ≠ 0 := by
    intro e
    apply hg
    rw [← row_again x,e]
    simp [mult]
  have h₁ : pair x (coords v w) = -(q.2.2*z) := eq_neg_of_add_eq_zero_left he
  have h₂ : pair x (coords v w) = (divisor x:ℤ)*pair (normRow x) (coords v w) := by
    rw [← mult_pair,row_again]
  refine ⟨normRow x,divisor x,q.2.2.natAbs,div_pos_row hg,Int.natAbs_pos.mpr hf.2.2,
    size_pos hz,?_,div_prim hg,hl,(coord_length q Trio.Slot.z).trans hb,?_,hc⟩
  · rw [Nat.coprime_iff_gcd_eq_one,divisor,Int.gcd_eq_natAbs,Nat.gcd_assoc]
    exact hp
  have e := congrArg Int.natAbs (h₂.symm.trans h₁)
  rwa [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_neg,
    Int.natAbs_mul,Int.natAbs_natCast] at e

end Sectors
end Runner
