import Orbit.DirectionLength

noncomputable section
open Finset
namespace Runner
namespace Directions
open Rational

variable {C : Chart} {h W U D p : ℕ} {l : Leaf C h W U}

def orderAt (l : Leaf C h W U) (p : ℕ) := h-ord p l.q
def known (l : Leaf C h W U) (p : ℕ) := ord p l.R - ord p l.q

lemma adaptive (b : Room h W U D) (hl : l.D = D)
    (hv : viable C b l) (hp : p ∈ l.R.primeFactors) :
    (C.frame b.dp).height l.α ≤ (orderAt l p:ℝ)/2*
      (Real.log (2*scale h W D)-Real.log 2) := by
  have hg := (primeSet _ _ hp).pow_dvd_iff_le_factorization l.pos.ne'
    |>.mpr (le_refl (ord p l.q))
  have he : (scale h W D)^(ord p l.q) ≤ l.q :=
    (pow_le_pow_left₀ (scale_pos ..).le (hv.2 p hp).le _).trans
      (by exact_mod_cast Nat.le_of_dvd l.pos hg)
  have hq : 0 < (l.q:ℝ) := by exact_mod_cast l.pos
  have hb := scale_pos h W D
  have he' := Real.log_le_log (pow_pos hb _) he
  have hl' := Real.log_le_log
    (mul_pos (pow_pos hq 2) (pow_pos ((C.frame b.dp).len_pos l.nz) 2)) (length_bound b hl)
  rw [Real.log_mul (by positivity) (by have := hv.1;positivity),
    Real.log_pow,Real.log_pow,Real.log_pow] at hl'
  rw [Real.log_pow] at he'
  rw [orderAt,Nat.cast_sub (exponent_lt b hl hv hp).le,Real.log_mul (by norm_num) hb.ne',
    Frame.height]
  push_cast at hl'
  linarith only [hl',he',mul_nonneg (Nat.cast_nonneg (α:=ℝ) (ord p l.q))
    (Real.log_nonneg b.scale_ge)]

lemma survives (b : Room h W U D) (hl : l.D = D)
    (hv : viable C b l) (hp : p ∈ l.R.primeFactors) :
    Rational.credit (orderAt l p) (known l p) p = Rational.credit h (ord p l.R) p := by
  have he := exponent_lt b hl hv hp
  have hg := l.data.rest.2 p (ord_prime_mem.mpr hp)
  rw [Rational.credit,Rational.credit,known,orderAt,show ord p l.R - ord p l.q + 1 -
    (h-ord p l.q) = ord p l.R + 1 - h by omega]

lemma charge_four (b : Room h W U D) (l : Leaf C h W U) :
    Real.log l.R ≤ 4* ∑ p ∈ l.R.primeFactors, Rational.credit h (ord p l.R) p := by
  rw [← prime_log_sum l.rpos,mul_sum]
  refine sum_le_sum fun p hp => ?_
  have hg := l.data.rest.2 p (ord_prime_mem.mpr hp)
  rw [powers,Rational.credit,← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Real.log_nonneg (by exact_mod_cast
    (primeSet _ p hp).pos))
  have : ord p l.R ≤ 4*(ord p l.R + 1 - h) := by have := b.top;omega
  exact_mod_cast this

end Directions
end Runner
