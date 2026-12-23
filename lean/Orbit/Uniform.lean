import Orbit.Grid30
import Orbit.Grid232
import Orbit.Metric

noncomputable section
open Finset
namespace Runner

variable {S : Finset ℕ} {k x b : ℝ}

theorem margin_strict (hk : 2 ≤ k) (hs : PosSet S) (hn : (S.card:ℝ) = k)
    (hb : 1/2 ≤ b) (hu : b ≤ 1) : delta < margin k S b := by
  obtain ⟨h,M⟩ := midway_exists hk hs hn
  rcases lt_or_ge k (2^28) with h|h
  · exact panel30.reject gauge30 M (.inl ⟨rfl,h⟩) hb hu
  exact panel232.reject gauge232 M (.inr ⟨rfl,h⟩) hb hu

lemma width_remainder (hx : 1 ≤ x) : 1/8-(1/x-1/2)^2/2 ≤ (x-1)/2 := by
  have hp : 0 < x := by linarith
  field_simp
  nlinarith only [mul_nonneg (sq_nonneg (x-1)) (show 0 ≤ x+1 by linarith)]

/-- A finite, strict, uniform lower bound in zero phase. -/
theorem uniform_survival (hk : 2 ≤ k) (hs : PosSet S) (hn : (S.card:ℝ) = k)
    (hx : 1 ≤ x) (hu : x ≤ 2) :
    x^2*(1/4000000-(x-1)/2) < survival k S 0 x := by
  have hp : 0 < x := by linarith
  have g := margin_strict hk hs hn (one_div_le_one_div_of_le hp hu)
    (by rw [div_le_iff₀ hp,one_mul];exact hx)
  rw [margin,one_div_one_div,delta] at g
  have h : 1/4000000-(x-1)/2 < (1/x)^2 * survival k S 0 x := by
    linarith only [g,width_remainder hx]
  rw [div_pow,one_pow,one_div (x^2),inv_mul_eq_div,lt_div_iff₀ (by positivity),mul_comm] at h
  exact h

theorem uniform_turn (hk : 2 ≤ k) (hs : PosSet S) (hn : (S.card:ℝ) = k) :
    1/4000000 < survival k S 0 1 := by
  simpa using uniform_survival hk hs hn (le_refl 1) (by norm_num)

theorem uniform_gap (hk : 2 ≤ k) (hs : PosSet S) (hn : (S.card:ℝ) = k) :
    1+5/10000000 < 2*k*ML S := by
  have hs' : S.Nonempty := card_pos.mp
    (by exact_mod_cast (show 0 < (S.card:ℝ) by linarith))
  exact ML_of_survival hs' (by linarith) (lt_of_eq_of_lt (by norm_num)
    (uniform_survival hk hs hn (by norm_num : (1:ℝ) ≤ 1+5/10000000) (by norm_num)))

end Runner
