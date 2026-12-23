import Orbit.CompletedCoefficients

noncomputable section
open Finset
namespace Runner
namespace Twelve.Coeff
variable {p : ℕ} (D : Coeff p)

lemma log_nat (n : ℕ) (hn : 0 < n) {b : ℝ} (hb : 0 ≤ b) (he : ord p n ≠ 0 → 1 ≤ b) :
    D.model.LogOK b n := by
  apply (D.threshold (D.rep n) _).mp
  have h := (D.represents n).relax (neg_nonpos.mpr hb)
  have k := (D.nat_log n hn).relax (show -b ≤ if ord p n = 0 then 0 else -1 by
    split
    · linarith
    next h' => exact neg_le_neg (he h'))
  simpa only [sub_add_cancel] using h.add k

lemma derivative (s : D.A.K) (hs : D.A.AtLeast 0 s)
    {b : ℝ} (hb : 0 ≤ b) (h : D.model.Smooth b s) :
    D.F.AtLeast (-b) (D.emb s*D.d s) := by
  have h' := (D.threshold (s*D.rep s) _).mpr h
  simpa only [sub_sub_cancel] using h'.sub ((D.weighted s hs).relax (neg_nonpos.mpr hb))

/-- O, Lemma 5.2 on X, for the two affine coordinates. -/
def zeroWeight {t : D.A.K} (M : Mark D.cover t) (g : ℝ) :=
  let u : D.A.K := M.u
  let x := 1-u
  let y := D.ζ-D.ζ^2*u
  ∀ s, (s=x/y ∨ s=y/x) → D.A.AtLeast 0 s →
    ∀ b : ℝ, 0 ≤ b → D.F.AtLeast (-b) (D.emb s * D.d s) → chartLoss p b ≤ g

lemma removeScale {x y c : D.A.K} (hx : x ≠ 0) (hy : y ≠ 0) (hc : c ≠ 0)
    {b : ℝ} (hb : 0 ≤ b) (h : D.A.v (c*y) ≤ D.A.v (c*x))
    (hs : D.model.Smooth b (c*x/(c*y))) :
    D.A.AtLeast 0 (x/y) ∧ D.F.AtLeast (-b) (D.emb (x/y)*D.d (x/y)) := by
  have h₀ : D.A.AtLeast 0 (x/y) := by
    right
    rw [D.A.times _ _ hc hy, D.A.times _ _ hc hx] at h
    change 0 ≤ D.model.v (x/y)
    rw [D.model.value_div hx hy]
    change 0 ≤ D.A.v x-D.A.v y
    linarith
  rw [mul_div_mul_left _ _ hc] at hs
  exact ⟨h₀,D.derivative _ h₀ hb hs⟩

lemma allows {t : D.A.K} {M : Mark D.cover t} {g : ℝ}
    (hg : D.zeroWeight M g) : Allows M g := by
  intro b hb h
  obtain ⟨c,hc,h⟩ := h
  rcases h with ⟨h,k⟩|⟨h,k⟩
  · obtain ⟨i,j⟩ := D.removeScale M.flag₁ M.flag₂ hc hb h k
    exact hg _ (Or.inl rfl) i b hb j
  · obtain ⟨i,j⟩ := D.removeScale M.flag₂ M.flag₁ hc hb h k
    exact hg _ (Or.inr rfl) i b hb j

end Twelve.Coeff
end Runner
