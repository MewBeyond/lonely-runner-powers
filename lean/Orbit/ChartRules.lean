import Orbit.FirstCoefficients

noncomputable section
open Finset
namespace Runner
namespace Twelve.Local
variable {p : ℕ} {A : Local p} {x y : A.K} {b : ℝ}

lemma Smooth.sum (hx : A.Smooth b x) (hy : A.Smooth b y)
    (hb : 0 ≤ b) (h : A.AtLeast 0 x) (g : A.AtLeast 0 y) : A.Smooth b (x+y) := by
  have he := ((A.integral_sum x y h g).relax (neg_nonpos.mpr hb)).add (Place.AtLeast.add hx hy)
  rwa [sub_add_cancel] at he

lemma minus (A : Local p) : A.LogOK 0 (-1) := by
  have he := A.integral_sum 1 (-1) (Or.inr A.one.ge) (Or.inr (by rw [A.neg,A.one]))
  rw [add_neg_cancel,zero_mul,one_mul,neg_one_mul,zero_sub,← sub_eq_add_neg,neg_sub] at he
  have h := he.add (show A.AtLeast 0 (A.d 1) by simpa [LogOK] using A.exact_one)
  rw [sub_add_cancel] at h
  simpa only [LogOK,neg_zero] using h

lemma LogOK.neg (hx : A.LogOK b x) (hb : 0 ≤ b) (h : x ≠ 0) : A.LogOK b (-x) := by
  simpa only [neg_one_mul] using (A.minus.raise hb).prod hx hb (by simp) h

lemma Smooth.neg (hx : A.Smooth b x) (hb : 0 ≤ b) (h : A.AtLeast 0 x) :
    A.Smooth b (-x) := by
  rcases eq_or_ne x 0 with rfl|he
  · simpa
  have hg := h.of_ne he
  exact ((hx.logOK he).neg (by linarith) he).smooth (by rw [A.neg];linarith)

lemma Smooth.diff (hx : A.Smooth b x) (hy : A.Smooth b y)
    (hb : 0 ≤ b) (h : A.AtLeast 0 x) (g : A.AtLeast 0 y) : A.Smooth b (x-y) := by
  rw [sub_eq_add_neg]
  exact hx.sum (hy.neg hb g) hb h g.neg

lemma Smooth.prod (hx : A.Smooth b x) (hy : A.Smooth b y)
    (hb : 0 ≤ b) (h : A.AtLeast 0 x) (g : A.AtLeast 0 y) : A.Smooth b (x*y) := by
  rcases eq_or_ne x 0 with rfl|ex
  · unfold Smooth;left;ring
  rcases eq_or_ne y 0 with rfl|ey
  · unfold Smooth;left;ring
  have h₁ := h.of_ne ex
  have h₂ := g.of_ne ey
  have hh := ((hx.logOK ex).raise (show b+A.v x ≤ b+A.v x+A.v y by linarith)).prod
    ((hy.logOK ey).raise (by linarith)) (by linarith) ex ey
  exact hh.smooth (by rw [A.times _ _ ex ey];linarith)

lemma value_div (A : Local p) {x y : A.K} (hx : x ≠ 0) (hy : y ≠ 0) :
    A.v (x/y) = A.v x-A.v y := by
  have h := A.times _ _ (div_ne_zero hx hy) hy
  rw [div_mul_cancel₀ _ hy] at h
  linarith

lemma Smooth.chart (hx : A.Smooth b x) (hy : A.Smooth b y)
    (hb : 0 ≤ b) (hx' : x ≠ 0) (hy' : y ≠ 0) (g : 0 ≤ A.v y) (h : A.v y ≤ A.v x) :
    A.Smooth (b+A.v y) (x/y) := by
  have he : A.LogOK (b+A.v x) (x/y*y) := by rw [div_mul_cancel₀ _ hy'];exact hx.logOK hx'
  exact (he.factor ((hy.logOK hy').raise (by linarith)) (by linarith)
    (div_ne_zero hx' hy') hy').smooth (by rw [A.value_div hx' hy'];linarith)

end Twelve.Local
end Runner
