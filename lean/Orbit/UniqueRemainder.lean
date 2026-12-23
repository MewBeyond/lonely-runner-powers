import Orbit.DirectionBins

noncomputable section
open Finset
namespace Runner
namespace Directions
open Rational

variable {C : Chart} {h W U D p m : ℕ} {x y : Leaf C h W U} {I J : Finset (Leaf C h W U)}

lemma shared_factor (x y : Leaf C h W U) (hd : x.D=y.D)
    (hx : m ∣ x.R) (hy : m ∣ y.R) :
    x.D*m ∣ (wedge x.row y.row).natAbs := by
  rw [C.prime_link x.dpos x.eq (y.eq.trans (by rw [hd])),Int.natAbs_mul,Int.natAbs_natCast]
  apply Nat.mul_dvd_mul_left
  rw [← Int.natAbs_natCast m, Int.natAbs_dvd_natAbs]
  apply dvd_sub
  · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (Int.ofNat_dvd.mpr hy) _) _
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Int.ofNat_dvd.mpr hx) _) _

lemma collision_aux (hp : p ∈ x.R.primeFactors) (hy : p ∈ y.R.primeFactors)
    (he : ord p x.R ≤ ord p y.R) (hd : x.D=y.D) (ha : wedge x.row y.row ≠ 0) :
    W^2 < 2*(wedge x.row y.row).natAbs := by
  have g := primeSet _ _ hp
  have h1 := (g.pow_dvd_iff_le_factorization x.rpos.ne').mpr (le_refl (ord p x.R))
  have h2 := ((primeSet _ _ hy).pow_dvd_iff_le_factorization y.rpos.ne').mpr he
  exact (x.data.decisive p hp).trans_le (Nat.mul_le_mul_left _
    (Nat.le_of_dvd (Int.natAbs_pos.mpr ha) (shared_factor x y hd h1 h2)))

structure Cluster (D : ℕ) (I : Finset (Leaf C h W U)) : Prop where
  sep : Distinct I
  fixed : ∀ l ∈ I, l.D = D
  tile_eq : ∀ x ∈ I, ∀ y ∈ I, tile W x.row = tile W y.row

lemma Cluster.sub (hc : Cluster D I) (hi : J ⊆ I) : Cluster D J :=
  ⟨fun x hx y hy => hc.sep x (hi hx) y (hi hy),fun l hl => hc.fixed l (hi hl),
    fun x hx y hy => hc.tile_eq x (hi hx) y (hi hy)⟩

lemma Cluster.unique (hc : Cluster D I) (hw : 0 < W)
    (hx : x ∈ I) (hy : y ∈ I) (hu : p ∈ x.R.primeFactors) (hv : p ∈ y.R.primeFactors) :
    x = y := by
  by_contra e
  have hd := (hc.fixed x hx).trans (hc.fixed y hy).symm
  rcases le_total (ord p x.R) (ord p y.R) with h|h
  · exact (collision_aux hu hv h hd (hc.sep x hx y hy e)).not_ge
      (same_tile hw x.small (hc.tile_eq x hx y hy))
  exact (collision_aux hv hu h hd.symm (hc.sep y hy x hx (Ne.symm e))).not_ge
    (same_tile hw y.small (hc.tile_eq y hy x hx))

end Directions
end Runner
