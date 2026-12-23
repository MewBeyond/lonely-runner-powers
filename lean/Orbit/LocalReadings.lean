import Orbit.BracketExpansion

noncomputable section
open Finset
namespace Runner
namespace Rational

/-- A nonzero layer reading in the coordinates of a determinant-one flag.
The primitive mark is (1,0), so β₂ and the sign can be absorbed in b,c. -/
def Realizes (p a j : ℕ) (B : ℤ) (x M : ℝ) : Prop :=
  ∃ (A : Prism) (Z b c y : A.K), A.Bracket p x Z ∧ b ∈ A.O ∧ c ∈ A.O ∧
    A.ξ^a ∣ Z*(A.ξ^j*y)-(Z^2*b+(B:A.K)*c) ∧ A.ev y ≠ 0 ∧ M = A.ν (A.ev y)

/-- One necessary condition on a continuously extended pivot in P.
The shift is measured after Frobenius, in units of log p times a rational. -/
def Continued (p a j : ℕ) (B : ℤ) (x M : ℝ) : Prop :=
  ∃ f : ℝ → ℝ, Continuous f ∧ f x=M ∧
    ∀ q : ℚ, 0≤(q:ℝ)*Real.log p → (q:ℝ)*Real.log p ≤ x →
      Realizes p a j B ((q:ℝ)*Real.log p) (f ((q:ℝ)*Real.log p))

variable {p a j m : ℕ} {B : ℤ} {x M : ℝ}

lemma Realizes.bound (h : Realizes p a j B x M) (hp : 0 < p) (hj : j<a)
    (hd : (p:ℤ)^m ∣ B) (hg : x ≤ (m+1-a:ℕ)*Real.log p) : x/2 ≤ M := by
  obtain ⟨A,Z,b,c,y,hz,hb,hc,he,hy,rfl⟩ := h
  apply hz.reading hj _ he hy
  exact (Prism.Fits.pure hb).add ((hz.contact hp B hd hg).times hc)

lemma Continued.bound (h : Continued p a j B x M) (hp : Nat.Prime p) (hj : j<a)
    (hn : 0 ≤ x) (hd : (p:ℤ)^m ∣ B) (hg : x ≤ (m+1-a:ℕ)*Real.log p) : x/2 ≤ M := by
  obtain ⟨f,hf,rfl,hr⟩ := h
  have hq (q : ℚ) (hu : 0≤(q:ℝ)*Real.log p) (hv : (q:ℝ)*Real.log p ≤ x) :
      (q:ℝ)*Real.log p / 2 ≤ f ((q:ℝ)*Real.log p) :=
    (hr q hu hv).bound hp.pos hj hd (hv.trans hg)
  rcases hn.eq_or_lt with rfl|hx
  · simpa using hq 0 (by simp) (by simp)
  let g := fun u => f u-u/2
  have hc : Continuous g := hf.sub (continuous_id.div_const _)
  by_contra! e
  have ht : 0 < -g x := by unfold g;linarith
  obtain ⟨δ,hδ,ha⟩ := Metric.continuousAt_iff.mp
    (hc.continuousAt (x:=x)) _ ht
  have hl : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
  obtain ⟨q,hu,hv⟩ := exists_rat_btwn (div_lt_div_of_pos_right
    (show max 0 (x-δ) < x by rw [max_lt_iff];exact ⟨hx,by linarith⟩) hl)
  rw [div_lt_iff₀ hl,max_lt_iff] at hu
  rw [lt_div_iff₀ hl] at hv
  have hb := ha (x:=(q:ℝ)*Real.log p) (by
    rw [Real.dist_eq,abs_lt];constructor <;> linarith only [hu.2,hv,hδ])
  rw [Real.dist_eq,abs_lt] at hb
  have hg' : 0 ≤ g ((q:ℝ)*Real.log p) := sub_nonneg.mpr (hq q hu.1.le hv.le)
  linarith only [hb.2,hg']

lemma Continued.zero (h : Continued p a j B 0 M) (hp : Nat.Prime p) (hj : j<a) :
    0 ≤ M := by
  simpa using h.bound hp hj le_rfl (m:=0) (by simp)
    (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hp.pos)))

end Rational
end Runner
