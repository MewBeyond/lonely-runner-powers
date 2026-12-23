import Orbit.SweepError

noncomputable section
open Finset
namespace Runner

/-- Uniform auxiliary shift on a short positive interval. -/
structure Step (η T : ℝ) : Prop where
  pos : 0 < T
  cap : T ≤ 1/32
  ep : 0 < η
  small : η ≤ 1

def stopAt (η T : ℝ) := (1+η)*T
def slide (η T : ℝ) (f : ℝ → ℝ) := avg T (stopAt η T) f / (η*T)
def spanAt (k M T d : ℝ) (v w : ℕ) :=
  spanCost k M v w + 2*|d| * T * pitch v w

variable {η T s d k M : ℝ} {I J : Tile} {v w : ℕ} {f : ℝ → ℝ}
namespace Step
variable (H : Step η T)
include H

lemma top : T < stopAt η T := by
  unfold stopAt;linarith only [mul_pos H.ep H.pos]
lemma double : stopAt η T ≤ 2*T := by
  unfold stopAt
  exact mul_le_mul_of_nonneg_right (by linarith [H.small]) H.pos.le
lemma small_d (hd : |d| ≤ 2) : |d| * stopAt η T ≤ 1/8 :=
  (mul_le_mul hd H.double (H.pos.trans H.top).le (by norm_num)).trans (by linarith [H.cap])
lemma bound (hd : |d| ≤ 2) (h : s ∈ Set.Ioo T (stopAt η T)) : |d*s| ≤ 1/8 := by
  rw [abs_mul,abs_of_pos (H.pos.trans h.1)]
  exact le_trans (mul_le_mul_of_nonneg_left h.2.le (abs_nonneg _)) (H.small_d hd)

lemma currency (P : Placement k M v w I J) (hd : |d| ≤ 2) :
    0 < spanAt k M T d v w ∧ spanAt k M T d v w ≤ pitch v w := by
  have h0 := H.pos
  unfold spanAt
  refine ⟨add_pos_of_pos_of_nonneg P.span_pos (by positivity),?_⟩
  have he : 2*|d| * T ≤ 1/8 := by
    apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd
      (by norm_num : (0:ℝ) ≤ 2)) h0.le)
    linarith [H.cap]
  linarith only [P.span_cap,mul_le_mul_of_nonneg_right he P.qpos.le,P.qpos]

lemma span_le (s : ℝ) (h : s ∈ Set.Icc T (stopAt η T)) (k M d : ℝ) (v w : ℕ) :
    spanCost k M v w + |d*s| * pitch v w ≤ spanAt k M T d v w := by
  unfold spanAt
  rw [abs_mul,abs_of_pos (H.pos.trans_le h.1)]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  linarith only [mul_le_mul_of_nonneg_left (h.2.trans H.double) (abs_nonneg d)]

omit H in
lemma diff (η T : ℝ) : stopAt η T - T = η*T := by
  unfold stopAt
  ring

lemma expectation {c e : ℝ} (hf : Tame f) (h : ∀ x ∈ Set.Ioo T (stopAt η T), |f x-c| ≤ e) :
    |slide η T f - c| ≤ e := by
  have hp := mul_pos H.ep H.pos
  have he := avg_error H.top.le (hf.band ..) h
  rw [diff] at he
  rw [slide,div_sub' hp.ne',abs_div,abs_of_pos hp,div_le_iff₀' hp]
  exact he

lemma dilate (hd : 0 < d) (f : ℝ → ℝ) :
    slide η T (fun s => f (d*s)) = avg (d*T) (d*stopAt η T) f / (d*(η*T)) := by
  rw [slide,avg_dilate H.top.le hd]
  have he := H.ep
  have ht := H.pos
  field_simp
end Step

lemma spanAt_swap (k M T d : ℝ) (v w : ℕ) :
    spanAt k M T (-d) w v = spanAt k M T d v w := by
  simp only [spanAt,spanCost,abs_neg,pitch_swap v w,high,max_comm (red w v)]

end Runner
