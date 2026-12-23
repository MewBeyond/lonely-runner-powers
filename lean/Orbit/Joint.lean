import Orbit.Overlap

noncomputable section
open Finset
namespace Runner
open MeasureTheory

def joint (v w : ℕ) (f g : ℕ → ℝ) (I J : Tile) (s : ℝ) :=
  ∑ n ∈ range v, ∑ m ∈ range w, (f n*g m) *
    (bit (site v n ≠ site w m)*overlap I J (site v n) (site w m) s)

def spread (v w : ℕ) (f g : ℕ → ℝ) (I J : Tile) (s : ℝ) :=
  ∑ z ∈ labelSet (pitch v w), pairRate v w f g z * intersectionLen I J (offset v w z) s

variable {v w n m : ℕ} {k M s : ℝ} {I J : Tile}

lemma joint_swap (v w : ℕ) (f g : ℕ → ℝ) (I J : Tile) (s : ℝ) :
    joint v w f g I J s = joint w v g f J I (-s) := by
  unfold joint
  rw [sum_comm]
  exact sum_congr rfl fun m _ => sum_congr rfl fun n _ => by
    rw [mul_comm (f n),overlap_swap,ne_comm]

lemma joint_tame (v w : ℕ) (f g : ℕ → ℝ) (I J : Tile) : Tame (joint v w f g I J) :=
  Tame.sum (F:=fun n s => ∑ m ∈ range w, (f n*g m) *
    (bit (site v n ≠ site w m)*overlap I J (site v n) (site w m) s))
    fun n _ => Tame.sum (F:=fun m s => (f n*g m) *
      (bit (site v n ≠ site w m)*overlap I J (site v n) (site w m) s)) fun _ _ =>
        ((overlap_tame ..).scale _).scale _

lemma spread_tame (v w : ℕ) (f g : ℕ → ℝ) (I J : Tile) : Tame (spread v w f g I J) :=
  Tame.sum (F:=fun z s => pairRate v w f g z * intersectionLen I J (offset v w z) s)
    fun _ _ => (intersection_tame ..).scale _

lemma joint_eq (hv : 0 < v) (hw : 0 < w)
    (hM : 0 < M) (hk : 32*M ≤ k) (hI : I.fits k M v) (hJ : J.fits k M w)
    (hs : |s| ≤ 1/8) (f g : ℕ → ℝ) :
    joint v w f g I J s = (v.gcd w:ℝ) * spread v w f g I J s := by
  have h0 : (0:ℝ) < v.gcd w := by exact_mod_cast Nat.gcd_pos_of_pos_left w hv
  unfold joint spread
  rw [mul_sum]
  symm
  simp only [pairRate,← mul_assoc,mul_div_cancel₀ _ h0.ne',sum_mul]
  rw [rotateSum]
  refine sum_congr rfl fun n hn => sum_congr rfl fun m hm => ?_
  rw [mul_assoc (f n*g m),overlap_lift hv hw hn hm hM hk hI hJ hs]
  simp only [mul_sum,mul_assoc]

lemma massAt_mean (I : Tile) (hv : 0 < v) (f : ℕ → ℝ) :
    I.massAt v f = I.len*v*labelMean v f := by
  unfold Tile.massAt labelMean
  field_simp

lemma massAt_pair (I J : Tile) (hv : 0 < v) (hw : 0 < w) (f g : ℕ → ℝ) :
    I.massAt v f * J.massAt w g =
      (v.gcd w:ℝ) * (I.len * (J.len * (pitch v w * (labelMean v f * labelMean w g)))) := by
  have he : (v:ℝ)*w = pitch v w*(v.gcd w:ℝ) := by exact_mod_cast product_pitch v w
  rw [massAt_mean I hv,massAt_mean J hw]
  linear_combination I.len*J.len*(labelMean v f*labelMean w g)*he
end Runner
