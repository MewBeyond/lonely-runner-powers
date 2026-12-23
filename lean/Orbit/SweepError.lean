import Orbit.Sliding

noncomputable section
open Finset
namespace Runner

variable {k M W x y a b : ℝ} {v w D : ℕ} {I J : Tile} {f g : ℕ → ℝ}

lemma sweep_label (h : (0:ℝ) < pitch v w) (x y a b : ℝ) (z : ℤ) :
    shiftTest a b x (offset v w z) y =
    bit (pitch v w*(x+a-y) < (z:ℝ) ∧ (z:ℝ) ≤ pitch v w*(x+b-y)) := by
  have he : offset v w z-x+y ∈ Set.Ioc a b ↔
      pitch v w*(x+a-y) < (z:ℝ) ∧ (z:ℝ) ≤ pitch v w*(x+b-y) := by
    rw [Set.mem_Ioc,offset,← lt_div_iff₀' h,← div_le_iff₀' h]
    constructor <;> intro g <;> constructor <;> linarith
  by_cases g : offset v w z-x+y ∈ Set.Ioc a b
  · exact (chi_pos g).trans (bit_on (he.mp g)).symm
  exact (chi_out g).trans (bit_off (mt he.mpr g)).symm

lemma sweep_error (H : Placement k M v w I J)
    (hD : 0 < D) (F : Labels D v f) (G : Labels D w g)
    (hW : 0 < W) (hu : W ≤ pitch v w) (ha : 0 ≤ a) (hb : a ≤ b)
    (hs : spanCost k M v w + b * pitch v w ≤ W)
    (hx : x ∈ Set.Ioo I.l I.r) (hy : y ∈ Set.Ioo J.l J.r) :
    |sweepRate v w f g a b x y -
      (b-a) * (pitch v w * (labelMean v f * labelMean w g))| ≤
      windowCost D v w W := by
  have e := H.both (s:=a) ⟨hx.1.le,hx.2.le⟩ ⟨hy.1.le,hy.2.le⟩
  have g1 := H.both (s:=b) ⟨hx.1.le,hx.2.le⟩ ⟨hy.1.le,hy.2.le⟩
  rw [abs_of_nonneg ha] at e
  rw [abs_of_nonneg (ha.trans hb)] at g1
  have h1 := (abs_le.mp (e.trans ((add_le_add le_rfl
    (mul_le_mul_of_nonneg_right hb H.qpos.le)).trans hs))).1
  have h2 := (abs_le.mp (g1.trans hs)).2
  rw [sweepRate,restrict_window ((neg_le_neg hu).trans h1) (h2.trans hu)
    _ _ (sweep_label H.qpos x y a b)]
  rw [show (b-a) * (pitch v w * (labelMean v f * labelMean w g)) =
    (pitch v w * (x+b-y)-pitch v w * (x+a-y)) * (labelMean v f * labelMean w g) by ring]
  exact window_bound hD H.hv H.hw F G hW h1 h2
    (mul_le_mul_of_nonneg_left (by linarith) H.qpos.le)

lemma slide_error (H : Placement k M v w I J)
    (hD : 0 < D) (F : Labels D v f) (G : Labels D w g)
    (hW : 0 < W) (hu : W ≤ pitch v w) (ha : 0 ≤ a) (hb : a ≤ b) (ht : b ≤ 1/8)
    (hs : spanCost k M v w + b * pitch v w ≤ W) :
    |avg a b (joint v w f g I J) - (b-a)*(I.massAt v f * J.massAt w g)| ≤
      (v.gcd w:ℝ)*I.len*J.len*windowCost D v w W := by
  have h0 : avg a b (joint v w f g I J) =
      (v.gcd w:ℝ) * avg a b (spread v w f g I J) := by
    rw [← avg_scale]
    exact avg_congr fun s h => joint_eq H.hv H.hw H.mpos H.hk H.left H.right
      (by rw [abs_of_nonneg (ha.trans h.1.le)];exact h.2.le.trans ht) _ _
  have e := sweepRate_tame v w f g a b
  have h1 := avg_error I.ord ((e.integrate J.l J.r).band ..) (fun x hx =>
    avg_error J.ord ((e.left x).band ..) fun y hy => sweep_error H hD F G hW hu ha hb hs hx hy)
  rw [h0,slide_spread hb,massAt_pair I J H.hv H.hw]
  unfold Tile.len
  have ht := mul_le_mul_of_nonneg_left h1 H.gpos.le
  rw [← abs_of_pos H.gpos,← abs_mul] at ht
  convert ht using 1
  · congr 1
    ring
  rw [abs_of_pos H.gpos];ring

end Runner
