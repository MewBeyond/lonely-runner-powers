import Orbit.Prism

noncomputable section
open Finset
namespace Runner
namespace Rational.Prism

variable {A : Prism} {Z : A.K} {p a m j : ℕ} {x : ℝ}

lemma Bracket.binomial (h : A.Bracket p x Z) (hp : 0<p)
    (hb : x ≤ (m+1-a:ℕ)*Real.log p) :
    A.Fits Z a ((p:A.K)^m) := by
  have he : (p:A.K)^m = ∑ n ∈ range (m+1),
      ((p:A.K)-A.ξ)^n * A.ξ^(m-n) * ↑(m.choose n) := by
    rw [← add_pow,sub_add_cancel]
  rw [he]
  apply sum_induction _ (A.Fits Z a) (fun _ _ => Fits.add) (Fits.zero ..)
  intro n hn
  rcases le_or_gt a (m-n) with g|g
  · apply Fits.trivial
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow A.ξ g) _) _
  have hpn : x ≤ n*Real.log p :=
    hb.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega))
      (Real.log_nonneg (by exact_mod_cast hp)))
  obtain ⟨v,hv,e⟩ := h.lift n hpn
  rw [e]
  exact ((Fits.pure hv).times (A.O.pow_mem A.ξ_mem _)).times (natCast_mem ..)

lemma Bracket.contact (h : A.Bracket p x Z) (hp : 0<p) (y : ℤ) (hy : (p:ℤ)^m ∣ y)
    (hb : x ≤ (m+1-a:ℕ)*Real.log p) : A.Fits Z a (y:A.K) := by
  obtain ⟨k,rfl⟩ := hy
  rw [Int.cast_mul,Int.cast_pow,Int.cast_natCast]
  exact (h.binomial hp hb).times (intCast_mem A.O k)

lemma Bracket.zeroWeight (h : A.Bracket p 0 Z) (a : ℕ) (y : ℤ) :
    A.Fits Z a (y:A.K) := by
  obtain ⟨v,hv,e⟩ := h.lift 0 (by simp)
  rw [pow_zero] at e
  exact (show A.Fits Z a 1 by rw [e];exact Fits.pure hv).times
    (intCast_mem A.O y) |>.elim fun w hw => ⟨w,hw.1,by simpa using hw.2⟩

lemma co_cancel (hc : IsCoprime A.ξ Z) {v w : A.K} (h : A.ξ^a ∣ Z*v-Z^2*w) :
    A.ξ^a ∣ v - Z*w :=
  hc.pow_left.dvd_of_dvd_mul_left (by rw [mul_sub,← mul_assoc,← sq];exact h)

lemma ev_cancel (hj : j<a) {y b : A.K} (he : A.ξ^a ∣ A.ξ^j*y-Z*(A.ξ^j*b)) :
    A.ev y = A.ev Z * A.ev b := by
  have hu : A.ξ ∣ y-Z*b := by
    have h := (pow_dvd_pow A.ξ hj).trans he
    rw [pow_succ,mul_left_comm Z,← mul_sub] at h
    exact (mul_dvd_mul_iff_left (pow_ne_zero j A.regular)).mp h
  obtain ⟨z,hz⟩ := hu
  have g := congrArg A.ev hz
  rw [map_sub,map_mul,map_mul,A.kill,zero_mul,sub_eq_zero] at g
  exact g

lemma Bracket.reading (h : A.Bracket p x Z) {y t : A.K}
    (hj : j<a) (hg : A.Fits Z a t) (he : A.ξ^a ∣ Z*(A.ξ^j*y)-t)
    (hy : A.ev y ≠ 0) : x/2 ≤ A.ν (A.ev y) := by
  obtain ⟨v,hv,hd⟩ := hg
  have h1 := co_cancel h.unit (show A.ξ^a ∣ Z*(A.ξ^j*y)-Z^2*v by
    rw [← sub_add_sub_cancel _ t _];exact dvd_add he hd)
  have h2 : A.ξ^j ∣ v := by
    have h3 := (pow_dvd_pow A.ξ hj.le).trans h1
    exact h.unit.pow_left.dvd_of_dvd_mul_left
      ((dvd_sub_right (dvd_mul_right ..)).mp h3)
  obtain ⟨b,rfl⟩ := h2
  have e := ev_cancel hj h1
  rw [e] at hy ⊢
  have hb := right_ne_zero_of_mul hy
  rw [A.log_mul _ _ h.ev_ne hb,h.order]
  exact le_add_of_nonneg_right (A.positive b (saturation j hv) hb)

end Rational.Prism
end Runner
