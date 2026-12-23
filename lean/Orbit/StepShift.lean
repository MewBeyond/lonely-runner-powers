import Orbit.Step

noncomputable section
open Finset
namespace Runner

def shiftError (η T d : ℝ) (v w : ℕ) (f g : ℕ → ℝ) (I J : Tile) :=
  |slide η T (fun s => joint v w f g I J (d*s)) - I.massAt v f * J.massAt w g|

variable {η T s d k M : ℝ} {I J : Tile} {v w D : ℕ} {f g : ℕ → ℝ}

lemma shift_nn (η T d : ℝ) (v w : ℕ) (f g : ℕ → ℝ) (I J : Tile) :
    0 ≤ shiftError η T d v w f g I J := abs_nonneg _

lemma shift_swap (η T d : ℝ) (v w : ℕ) (f g : ℕ → ℝ) (I J : Tile) :
    shiftError η T d v w f g I J = shiftError η T (-d) w v g f J I := by
  unfold shiftError
  rw [mul_comm (I.massAt v f)]
  simp_rw [joint_swap v w f g I J,neg_mul]

lemma shift_fixed (P : Placement k M v w I J)
    (hD : 0 < D) (F : Labels D v f) (G : Labels D w g)
    (H : Step η T) (hd : |d| ≤ 2) :
    shiftError η T d v w f g I J ≤
      (v.gcd w:ℝ)*min I.len J.len*windowCost D v w (spanAt k M T d v w) := by
  obtain ⟨h1,h2⟩ := H.currency P hd
  apply H.expectation ((joint_tame ..).comp (u:=fun s => d*s) (by fun_prop))
  exact fun s h => fixed_min_error P hD F G h1 h2
    (H.span_le s ⟨h.1.le,h.2.le⟩ ..) (H.bound hd h)

lemma shift_positive (P : Placement k M v w I J)
    (hD : 0 < D) (F : Labels D v f) (G : Labels D w g)
    (H : Step η T) (hd : |d| ≤ 2) (h : 0 < d) :
    |d| * (η*T) * shiftError η T d v w f g I J ≤
      (v.gcd w:ℝ)*I.len*J.len*windowCost D v w (spanAt k M T d v w) := by
  obtain ⟨h1,h2⟩ := H.currency P hd
  have h0 := mul_pos h (mul_pos H.ep H.pos)
  have hs := H.span_le _ (show stopAt η T ∈ Set.Icc T (stopAt η T) from
    ⟨H.top.le,le_rfl⟩) k M d v w
  rw [abs_of_pos (mul_pos h (H.pos.trans H.top))] at hs
  have he := slide_error P hD F G h1 h2 (mul_pos h H.pos).le
    (mul_le_mul_of_nonneg_left H.top.le h.le)
    ((le_abs_self _).trans (by rw [abs_mul,abs_of_pos (H.pos.trans H.top)];exact H.small_d hd)) hs
  rw [← mul_sub,Step.diff] at he
  rw [abs_of_pos h,shiftError,H.dilate h,div_sub' h0.ne',abs_div,abs_of_pos h0,
    mul_div_cancel₀ _ h0.ne']
  exact he

lemma shift_general (P : Placement k M v w I J)
    (hD : 0 < D) (F : Labels D v f) (G : Labels D w g)
    (H : Step η T) (hd : |d| ≤ 2) :
    |d| * (η*T) * shiftError η T d v w f g I J ≤
      (v.gcd w:ℝ)*I.len*J.len*windowCost D v w (spanAt k M T d v w) := by
  rcases lt_trichotomy d 0 with h|h|h
  · have g' := shift_positive P.swap hD G F H (by rwa [abs_neg]) (neg_pos.mpr h)
    rw [shift_swap]
    rw [abs_neg,spanAt_swap,windowCost_flip,Nat.gcd_comm,mul_right_comm _ J.len] at g'
    exact g'
  · have ht := windowCost_pos D v w (H.currency P hd).1
    have := I.len_nn
    have := J.len_nn
    rw [h,abs_zero,zero_mul,zero_mul] at *
    positivity
  exact shift_positive P hD F G H hd h

end Runner
