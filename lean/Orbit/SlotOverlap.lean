import Orbit.PivotSlots

noncomputable section
open Finset
namespace Runner
namespace Rational

/-- Intersection of [1,T) with its dilate by p^i for positive i. -/
def overlap (p a : ℕ) (T : ℝ) :=
  Real.log p * ∑ i ∈ Ico 1 (⌊T⌋₊+1), avg ((p:ℝ)^i) T (fun u => (a:ℝ)^2 * (1/u^2))

lemma r_area {b T : ℝ} (hb : 0 < b) (ht : 0 < T) :
    avg b T (fun u => 1/u^2) = max (1/b-1/T) 0 := by
  rcases le_total b T with h|h
  · rw [max_eq_left (sub_nonneg.mpr (one_div_le_one_div_of_le hb h))]
    have he := integral_zpow (a:=b) (b:=T) (n:=-2) (Or.inr
      ⟨by decide,by rw [Set.uIcc_of_le h];exact fun e => hb.not_ge e.1⟩)
    rw [avg_eq h]
    have eq : ∀ u : ℝ, 1/u^2 = u^(-2:ℤ) := by intro u;norm_num [zpow_neg,one_div];rfl
    simp_rw [eq]
    rw [he]
    norm_num [one_div]
    ring
  rw [max_eq_right (sub_nonpos.mpr (one_div_le_one_div_of_le ht h))]
  simp [avg,Set.Ioo_eq_empty_of_le h]

lemma scalar_eq {p : ℕ} {T : ℝ} (hp : Nat.Prime p) (ht : 2 ≤ T) (a : ℕ) :
    overlap p a T / 2 = scalar p a T := by
  have hn : (0:ℝ)<p := by exact_mod_cast hp.pos
  have hT : 0 < T := by linarith
  unfold overlap scalar
  have e (i : ℕ) := r_area (show 0 < (p:ℝ)^i by positivity) hT
  simp_rw [avg_scale,e]
  rw [← mul_sum]
  ring

end Rational
end Runner
