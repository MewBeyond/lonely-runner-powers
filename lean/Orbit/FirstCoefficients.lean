import Orbit.DepthRing

noncomputable section
open Finset
namespace Runner
namespace Twelve
variable {p : ℕ}

/-- The two congruences are the product rule modulo changes of roots
and the polynomial rule applied to addition, O Lemma 4.1. The chosen
representative d is the logarithmic derivative for nonzero arguments. -/
structure Local (p : ℕ) extends Place p where
  d : K → K
  log_prod : ∀ x y, x ≠ 0 → y ≠ 0 → toPlace.AtLeast 0 (d (x*y) - (d x + d y))
  integral_sum : ∀ x y, toPlace.AtLeast 0 x → toPlace.AtLeast 0 y →
    toPlace.AtLeast 0 ((x+y)*d (x+y) - (x*d x+y*d y))

namespace Local
open Place
variable {A : Local p} {x y z : A.K} {b c : ℝ}

def LogOK (A : Local p) (b : ℝ) (x : A.K) := A.AtLeast (-b) (A.d x)
def Smooth (A : Local p) (b : ℝ) (x : A.K) := A.AtLeast (-b) (x*A.d x)

lemma LogOK.raise (hx : A.LogOK b x) (h : b ≤ c) : A.LogOK c x :=
  Place.AtLeast.relax hx (neg_le_neg h)

lemma Smooth.raise (hx : A.Smooth b x) (h : b ≤ c) : A.Smooth c x :=
  Place.AtLeast.relax hx (neg_le_neg h)

lemma LogOK.smooth (hx : A.LogOK b x) (h : b-A.v x ≤ c) : A.Smooth c x :=
  ((show A.AtLeast (A.v x) x from Or.inr le_rfl).mul hx).relax (by linarith)

lemma Smooth.logOK (hx : A.Smooth b x) (h : x ≠ 0) : A.LogOK (b+A.v x) x :=
  (Place.AtLeast.cancel hx h).relax (by linarith)

lemma LogOK.prod (hx : A.LogOK b x) (hy : A.LogOK b y) (hb : 0 ≤ b)
    (h : x ≠ 0) (g : y ≠ 0) : A.LogOK b (x*y) := by
  have he := ((A.log_prod x y h g).relax (neg_nonpos.mpr hb)).add (Place.AtLeast.add hx hy)
  rwa [sub_add_cancel] at he

lemma LogOK.factor (h : A.LogOK b (x*y)) (hy : A.LogOK b y) (hb : 0 ≤ b)
    (hx : x ≠ 0) (g : y ≠ 0) : A.LogOK b x := by
  have he := (Place.AtLeast.sub h ((A.log_prod x y hx g).relax (neg_nonpos.mpr hb))).sub hy
  rwa [sub_sub_cancel,add_sub_cancel_right] at he

lemma exact_one (A : Local p) : A.LogOK 0 1 := by
  have he := A.log_prod 1 1 one_ne_zero one_ne_zero
  rw [one_mul,show A.d 1-(A.d 1 + A.d 1) = -A.d 1 by ring] at he
  simpa [LogOK] using he.neg

lemma congr_mul (hx : x ≠ 0) (n : ℕ) :
    A.AtLeast 0 (A.d (x^n) - (n:A.K)*A.d x) := by
  induction n with
  | zero =>
    simpa only [LogOK,neg_zero,pow_zero,Nat.cast_zero,zero_mul,sub_zero] using A.exact_one
  | succ n ih =>
    rw [pow_succ]
    have hg := (A.log_prod _ _ (pow_ne_zero n hx) hx).add ih
    convert hg using 1
    push_cast;ring

lemma LogOK.root {n : ℕ} (h : A.LogOK b (x^n)) (hb : 0 ≤ b) (hn : n ≠ 0) (hx : x ≠ 0) :
    A.LogOK (b+A.v (n:A.K)) x := by
  have hg := Place.AtLeast.sub h ((congr_mul hx n).relax (neg_nonpos.mpr hb))
  rw [sub_sub_cancel] at hg
  exact (hg.cancel (by exact_mod_cast hn)).relax (by linarith)

end Local
end Twelve
end Runner
