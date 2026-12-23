import Orbit.Base

noncomputable section
open Finset
namespace Runner
namespace Twelve

def two (p : ℕ) : ℝ := if p=2 then 1 else 0
def three (p : ℕ) : ℝ := if p=3 then 1 else 0
lemma two_nn (p : ℕ) : 0 ≤ two p := by unfold two;split <;> norm_num
lemma three_nn (p : ℕ) : 0 ≤ three p := by unfold three;split <;> norm_num

/-- Valuations are normalized at the rational prime. At zero use
AtLeast instead of assigning an infinite value to the real function v. -/
structure Place (p : ℕ) where
  K : Type
  [asField : Field K]
  [charZero : CharZero K]
  v : K → ℝ
  plus : ∀ x y, x ≠ 0 → y ≠ 0 → x+y ≠ 0 → min (v x) (v y) ≤ v (x+y)
  times : ∀ x y, x ≠ 0 → y ≠ 0 → v (x*y) = v x+v y
  at_two : v 2 = two p
  at_three : v 3 = three p

attribute [instance] Place.asField Place.charZero

namespace Place
variable {p : ℕ} {A : Place p} {x y : A.K} {b c : ℝ}

def AtLeast (A : Place p) (b : ℝ) (x : A.K) := x = 0 ∨ b ≤ A.v x

lemma AtLeast.of_ne (hx : A.AtLeast b x) (h : x ≠ 0) : b ≤ A.v x :=
  hx.resolve_left h

lemma AtLeast.relax (hx : A.AtLeast b x) (h : c ≤ b) : A.AtLeast c x :=
  hx.imp_right h.trans

lemma AtLeast.add (hx : A.AtLeast b x) (hy : A.AtLeast b y) : A.AtLeast b (x+y) := by
  rcases eq_or_ne x 0 with rfl|h
  · simpa using hy
  rcases eq_or_ne y 0 with rfl|g
  · simpa using hx
  exact or_iff_not_imp_left.mpr fun e =>
    (le_min (hx.of_ne h) (hy.of_ne g)).trans (A.plus x y h g e)

lemma one (A : Place p) : A.v 1 = 0 := by
  have h := A.times _ _ one_ne_zero one_ne_zero
  rw [mul_one] at h
  linarith

lemma pow (A : Place p) {x : A.K} (hx : x ≠ 0) (n : ℕ) :
    A.v (x^n) = n*A.v x := by
  induction n with
  | zero => simp [one]
  | succ n ih =>
    rw [pow_succ,A.times _ _ (pow_ne_zero _ hx) hx,ih]
    push_cast;ring

lemma neg (A : Place p) (x : A.K) : A.v (-x) = A.v x := by
  rcases eq_or_ne x 0 with rfl|h
  · simp
  have he := A.pow (neg_ne_zero.mpr h) 2
  rw [neg_sq,A.pow h] at he
  push_cast at he;linarith

lemma AtLeast.neg (hx : A.AtLeast b x) : A.AtLeast b (-x) := by
  rwa [AtLeast,neg_eq_zero,Place.neg]
lemma AtLeast.sub (hx : A.AtLeast b x) (hy : A.AtLeast b y) : A.AtLeast b (x-y) := by
  rw [sub_eq_add_neg];exact hx.add hy.neg

lemma AtLeast.mul (hx : A.AtLeast b x) (hy : A.AtLeast c y) :
    A.AtLeast (b+c) (x*y) := by
  rcases eq_or_ne x 0 with rfl|h
  · left;simp
  rcases eq_or_ne y 0 with rfl|g
  · left;simp
  right;rw [A.times x y h g];exact add_le_add (hx.of_ne h) (hy.of_ne g)

lemma AtLeast.cancel (h : A.AtLeast b (x*y)) (hx : x ≠ 0) :
    A.AtLeast (b-A.v x) y := by
  rcases eq_or_ne y 0 with rfl|hy
  · exact Or.inl rfl
  have he := h.of_ne (mul_ne_zero hx hy)
  rw [A.times _ _ hx hy] at he
  right;linarith

end Place
end Twelve
end Runner
