import Orbit.FinalExponents
import Orbit.RotatedCount

/-! Count positions admitting at least one large relation. The cost
of taking all multiples on a line is charged separately. -/

noncomputable section
open Finset
namespace Runner
namespace Sectors
open Trio

variable {S : Finset ℕ} {I : Finset Cell} {h j : ℕ}

lemma small_fee (e : Level h j) (hi : I ⊆ positions S j)
    (ht : ∀ u ∈ I, allTiny h j u) :
    (I.card:ℝ) ≤ (S.card:ℝ)^2 * bp ((1-margin h)*j-1) := by
  rcases I.eq_empty_or_nonempty with rfl|hne
  · rw [card_empty,Nat.cast_zero]
    exact mul_nonneg (sq_nonneg _) (bp_nn _)
  have he := (ht hne.choose hne.choose_spec).1
  have hj : (14400:ℝ) ≤ j := by exact_mod_cast e.large
  subst h
  refine (tiny_price (j:=j) (S:=S) (I:=I) (fun _ g => (pos_iff.mp (hi g)).1)
    (fun u g => (ht u g).2)).trans (mul_le_mul_of_nonneg_left (bp_mono ?_) (sq_nonneg _))
  norm_num [margin]
  linarith only [hj]

theorem position_count (P₀ : Rational.P) (e : Level h j) (H : ValGap h S) (hs : PosSet S) :
    ((positions S j).card:ℝ) ≤ (S.card:ℝ)^2*bp ((1-margin h)*j) := by
  let cost := (S.card:ℝ)^2 * bp ((1-margin h)*j-1)
  have he : (S.card:ℝ)^2*bp ((1-margin h)*j) = cost+cost := by
    unfold cost
    rw [bp_sub,bp_one]
    ring
  rw [he]
  apply card_cases (allTiny h j)
  · exact fun _ g => small_fee e g
  exact fun _ g b => (detected_count P₀ e H hs g b).trans
    (mul_le_mul_of_nonneg_left (fee_le e) (sq_nonneg _))

theorem large_three (P₀ : Rational.P) (H : ValGap 3 S) (hs : PosSet S) :
    LargeLines S start₃ (1/256) :=
  fun j g => by
    have hh := position_count P₀ (j:=j) (h:=3) (.inl ⟨rfl,g⟩) H hs
    rw [margin,if_pos rfl] at hh
    exact hh

theorem large_four (P₀ : Rational.P) (H : ValGap 4 S) (hs : PosSet S) :
    LargeLines S start₄ (1/5) :=
  fun j g => by
    have hh := position_count P₀ (j:=j) (h:=4) (.inr ⟨rfl,g⟩) H hs
    rw [margin,if_neg (by decide)] at hh
    exact hh

end Sectors
end Runner
