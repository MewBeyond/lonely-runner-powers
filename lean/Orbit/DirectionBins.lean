import Orbit.DirectionData

noncomputable section
open Finset
namespace Runner
namespace Directions
open Rational

def tileAxis (W : ℕ) (x : ℤ) := 4*x/W
def tile (W : ℕ) (x : Line) := (tileAxis W x.1,tileAxis W x.2)
def tiles : Finset Line := (Icc (-4) 4) ×ˢ (Icc (-4) 4)

lemma tiles_card : tiles.card = 81 := by
  rw [tiles,card_product,Int.card_Icc];rfl

variable {W : ℕ}

lemma tileAxis_mem (hw : 0 < W) {x : ℤ} (h : x.natAbs ≤ W) : tileAxis W x ∈ Icc (-4) 4 := by
  have hp : (0:ℤ) < W := by exact_mod_cast hw
  rw [mem_Icc,tileAxis,Int.le_ediv_iff_mul_le hp]
  constructor
  · omega
  apply Int.le_of_lt_add_one
  rw [Int.ediv_lt_iff_lt_mul hp]
  omega

lemma tile_mem (hw : 0 < W) {x : Line} (h : size x ≤ W) : tile W x ∈ tiles :=
  mem_product.mpr ⟨tileAxis_mem hw (max_le_iff.mp h).1,tileAxis_mem hw (max_le_iff.mp h).2⟩

lemma tileAxis_width (hw : 0 < W) {x y : ℤ} (h : tileAxis W x = tileAxis W y) :
    4*(x-y).natAbs ≤ W := by
  have hp : (0:ℤ) < W := by exact_mod_cast hw
  unfold tileAxis at h
  have hx := Int.ediv_mul_le (4*x) hp.ne'
  have hx' := Int.lt_ediv_add_one_mul_self (4*x) hp
  have hy := Int.ediv_mul_le (4*y) hp.ne'
  have hy' := Int.lt_ediv_add_one_mul_self (4*y) hp
  rw [h] at hx hx'
  rw [add_mul,one_mul] at hx' hy'
  omega

lemma same_tile {x y : Line} (hw : 0 < W) (hx : size x ≤ W) (h : tile W x = tile W y) :
    2*(wedge x y).natAbs ≤ W^2 := by
  obtain ⟨e,g⟩ := Prod.mk.inj h
  obtain ⟨ha,hb⟩ := max_le_iff.mp hx
  rw [show wedge x y = x.2*(x.1-y.1)-x.1*(x.2-y.2) by rw [wedge];ring]
  have h1 := Nat.mul_le_mul hb (tileAxis_width hw e)
  have h2 := Nat.mul_le_mul ha (tileAxis_width hw g)
  have h3 := Int.natAbs_sub_le (x.2*(x.1-y.1)) (x.1*(x.2-y.2))
  rw [Int.natAbs_mul,Int.natAbs_mul] at h3
  rw [pow_two]
  linarith only [h1,h2,h3]

end Directions
end Runner
