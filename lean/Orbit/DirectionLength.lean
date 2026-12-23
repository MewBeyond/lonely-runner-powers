import Orbit.DirectionScale

noncomputable section
open Finset
namespace Runner
namespace Directions
open Rational

variable {C : Chart} {h W U D p : ℕ} {l x y : Leaf C h W U}

lemma Leaf.reframe (l : Leaf C h W U) {D : ℕ} (hd : 0 < D) (he : l.D = D) :
    mult l.q ((C.frame hd).act l.α) = l.row := by
  subst D; exact l.coords

lemma independent {hD : 0 < D} (hx : x.D = D) (hy : y.D = D) (hn : wedge x.row y.row ≠ 0) :
    1 ≤ (C.frame hD).len x.α * (C.frame hD).len y.α := by
  have h : wedge x.α y.α ≠ 0 := by
    rw [← x.reframe hD hx,← y.reframe hD hy,mult_wedge,Frame.wedge_act] at hn
    intro e
    simp [e] at hn
  refine le_trans ?_ (Frame.area_bound _ _ _)
  have he : (1:ℝ) ≤ (wedge x.α y.α).natAbs := by exact_mod_cast Int.natAbs_pos.mpr h
  rwa [Int.cast_natAbs,Int.cast_abs] at he

lemma length_bound (b : Room h W U D) (hl : l.D = D) :
    (l.q:ℝ)^2*((C.frame b.dp).len l.α)^2 ≤ (scale h W D)^h := by
  let v := (C.frame b.dp).act l.α
  have h1 : eucl l.row = l.q*eucl v := by
    rw [← l.reframe b.dp hl, mult_len]
  have h2 := eucl_two l.row
  rw [h1,mul_pow] at h2
  have h3 : 2*(size l.row:ℝ)^2 ≤ 2*(W:ℝ)^2 := by gcongr;exact l.small
  have hp : (0:ℝ) < D := by exact_mod_cast b.dp
  change (l.q:ℝ)^2*(eucl v/Real.sqrt D)^2 ≤ _
  rw [div_pow,Real.sq_sqrt hp.le,← mul_div_assoc,div_le_iff₀ hp,b.exact_scale]
  exact h2.trans h3

def viable (C : Chart) {h W U D : ℕ} (b : Room h W U D) (l : Leaf C h W U) :=
  1 ≤ (C.frame b.dp).len l.α ∧
  ∀ p ∈ l.R.primeFactors, scale h W D < p

lemma exponent_lt (b : Room h W U D) (hl : l.D = D)
    (hv : viable C b l) (hp : p ∈ l.R.primeFactors) : ord p l.q < h := by
  have hg := (primeSet _ _ hp).pow_dvd_iff_le_factorization l.pos.ne'
    |>.mpr (le_refl (ord p l.q))
  have he : (p:ℝ)^(ord p l.q) ≤ l.q := by exact_mod_cast Nat.le_of_dvd l.pos hg
  by_contra! e
  have hu : (scale h W D)^h < l.q :=
    (pow_lt_pow_left₀ (hv.2 p hp) (scale_pos ..).le b.hp.ne').trans_le
      ((pow_le_pow_right₀ (b.scale_ge.trans (hv.2 p hp).le) e).trans he)
  have hq : (1:ℝ) ≤ l.q := by exact_mod_cast l.pos
  exact hu.not_ge ((le_self_pow₀ hq (by decide : 2 ≠ (0:ℕ))).trans
    ((le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ hv.1)).trans (length_bound b hl)))

end Directions
end Runner
