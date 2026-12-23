import Orbit.LatticeChart

noncomputable section
open Finset
namespace Runner
namespace Directions
open Rational

def Admits (h W U : ℕ) (Y x : Line) :=
  size x ≤ W ∧ ∃ (n : ℕ) (c : ℤ), Thick h n ∧ W^2 < 2*n ∧ c ≠ 0 ∧
    c.natAbs ≤ U^2 ∧ pair x Y = n*c

structure Leaf (C : Chart) (h W U : ℕ) where
  row : Line
  c : ℤ
  D : ℕ
  R : ℕ
  q : ℕ
  α : Line
  small : size row ≤ W
  coeff : c ≠ 0
  bound : c.natAbs ≤ U^2
  data : Split h W (D*R) D R
  eq : pair row C.Y = D*(R*c)
  pos : 0 < q
  base : prim α
  nz : α.2 ≠ 0
  coords : mult q ((C.frame data.initial.1).act α) = row
  freq : q*α.2 = R*c

variable {C : Chart} {h W U D : ℕ}

lemma make_leaf {x : Line} (ha : Admits h W U C.Y x) (hw : 2 ≤ W) :
    ∃ l : Leaf C h W U, l.row = x := by
  obtain ⟨hx,n,c,hn,hb,hc,hu,he⟩ := ha
  obtain ⟨D,R,hs⟩ := split_exists hn hw hb
  have e := hs.whole
  subst n
  rw [Nat.cast_mul,mul_assoc] at he
  obtain ⟨q,α,hq,hy,hz,g,gg⟩ := C.normalized hs.initial.1 he
    (mul_ne_zero (by exact_mod_cast hs.rest.1.ne') hc)
  exact ⟨⟨x,c,D,R,q,α,hx,hc,hu,hs,he,hq,hy,hz,g,gg⟩,rfl⟩

namespace Leaf
variable (l : Leaf C h W U)

lemma dpos : 0 < l.D := l.data.initial.1
lemma rpos : 0 < l.R := l.data.rest.1
lemma rp : 1 < l.R := l.data.left

lemma tag_ne : pair l.row C.Y ≠ 0 := by
  rw [l.eq]
  exact mul_ne_zero (by exact_mod_cast l.dpos.ne')
    (mul_ne_zero (by exact_mod_cast l.rpos.ne') l.coeff)

lemma row_ne : l.row ≠ 0 := fun e => l.tag_ne (by simp [e,pair])

lemma tag_size : (pair l.row C.Y).natAbs ≤ l.D*l.R*U^2 := by
  rw [l.eq,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast,← mul_assoc]
  exact Nat.mul_le_mul_left _ l.bound

lemma factor : l.q * l.α.2.natAbs = l.R*l.c.natAbs := by
  simpa only [Int.natAbs_mul,Int.natAbs_natCast] using congrArg Int.natAbs l.freq

lemma reserve_power (p : ℕ) (hp : p ∈ l.R.primeFactors) :
    ((p:ℤ)^(ord p l.R - ord p l.q)) ∣ l.α.2 := by
  have g := (primeSet _ p hp).pow_dvd_iff_le_factorization (k:=ord p l.R - ord p l.q) (Int.natAbs_pos.mpr l.nz).ne'
  rw [← Int.natAbs_dvd_natAbs,Int.natAbs_pow,Int.natAbs_natCast,g]
  change _ ≤ ord p _
  have he := congrArg (ord p) l.factor
  rw [ord_mul l.pos (Int.natAbs_pos.mpr l.nz),ord_mul l.rpos
    (Int.natAbs_pos.mpr l.coeff)] at he
  omega

end Leaf

def Distinct (I : Finset (Leaf C h W U)) :=
  ∀ x ∈ I, ∀ y ∈ I, x ≠ y → wedge x.row y.row ≠ 0

end Directions
end Runner
