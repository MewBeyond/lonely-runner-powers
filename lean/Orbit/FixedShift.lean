import Orbit.TilePair

noncomputable section
open Finset
namespace Runner
variable {k M s W x l r : ℝ} {v w D Q : ℕ} {I J : Tile} {f g : ℕ → ℝ}

lemma restrict_window (hl : -(Q:ℝ) ≤ l) (hr : r ≤ Q)
    (F G : ℤ → ℝ) (h : ∀ z, G z = bit (l < (z:ℝ) ∧ (z:ℝ) ≤ r)) :
    ∑ z ∈ labelSet Q, F z * G z = ∑ z ∈ window l r, F z := by
  have e : (labelSet Q).filter (fun z : ℤ => l < (z:ℝ) ∧ (z:ℝ) ≤ r) = window l r := by
    ext z
    rw [mem_filter,labelSet_mem,mem_window]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h =>
      ⟨⟨h.1,abs_le.mpr ⟨hl.trans h.2.1.le,h.2.2.trans hr⟩⟩,h.2⟩⟩
  rw [← e,sum_filter]
  exact sum_congr rfl fun z _ => by rw [h,mul_comm,bit_mul]

def sliceRate (v w : ℕ) (f g : ℕ → ℝ) (J : Tile) (s x : ℝ) :=
  ∑ z ∈ labelSet (pitch v w), pairRate v w f g z * J.bar (x+s-offset v w z)

lemma slice_tame (v w : ℕ) (f g : ℕ → ℝ) (J : Tile) (s : ℝ) :
    Tame (sliceRate v w f g J s) :=
  Tame.sum (F:=fun z x => pairRate v w f g z * J.bar (x+s-offset v w z))
    fun z _ => (J.bar_tame.comp (u:=fun x => x+s-offset v w z) (by fun_prop)).scale _

lemma slice_spread (v w : ℕ) (f g : ℕ → ℝ) (I J : Tile) (s : ℝ) :
    spread v w f g I J s = avg I.l I.r (sliceRate v w f g J s) := by
  let F := fun z x => pairRate v w f g z * J.bar (x+s-offset v w z)
  have h (z : ℤ) (_ : z ∈ labelSet (pitch v w)) : Band I.l I.r (F z) :=
    ((J.bar_tame.comp (u:=fun x => x+s-offset v w z) (by fun_prop)).scale _).band ..
  exact Eq.trans (sum_congr rfl fun z _ => (avg_scale ..).symm) (avg_sum h).symm

lemma fixed_label (h : (0:ℝ) < pitch v w) (J : Tile) (s x : ℝ) (z : ℤ) :
    J.bar (x+s-offset v w z) =
    bit (pitch v w * (x+s-J.r) < (z:ℝ) ∧ (z:ℝ) ≤ pitch v w * (x+s-J.l)) := by
  have he : x+s-offset v w z ∈ J.line ↔
      pitch v w * (x+s-J.r) < (z:ℝ) ∧ (z:ℝ) ≤ pitch v w * (x+s-J.l) := by
    rw [Tile.line,Set.mem_Ico,offset,← lt_div_iff₀' h,← div_le_iff₀' h]
    constructor <;> intro g <;> constructor <;> linarith
  by_cases g : x+s-offset v w z ∈ J.line
  · exact (chi_pos g).trans (bit_on (he.mp g)).symm
  exact (chi_out g).trans (bit_off (mt he.mpr g)).symm

lemma fixed_slice_error (H : Placement k M v w I J)
    (hD : 0 < D) (F : Labels D v f) (G : Labels D w g)
    (hW : 0 < W) (hu : W ≤ pitch v w) (hs : spanCost k M v w + |s| * pitch v w ≤ W)
    (hx : x ∈ Set.Ioo I.l I.r) :
    |sliceRate v w f g J s x - J.len * (pitch v w * (labelMean v f * labelMean w g))| ≤
      windowCost D v w W := by
  have h1 := (abs_le.mp ((H.both ⟨hx.1.le,hx.2.le⟩ ⟨J.ord,le_rfl⟩).trans hs)).1
  have h2 := (abs_le.mp ((H.both ⟨hx.1.le,hx.2.le⟩ ⟨le_rfl,J.ord⟩).trans hs)).2
  have h := H.qpos
  rw [sliceRate,restrict_window ((neg_le_neg hu).trans h1) (h2.trans hu)
    _ _ (fixed_label h J s x)]
  rw [show J.len * (pitch v w * (labelMean v f * labelMean w g)) =
    (pitch v w * (x+s-J.l)-pitch v w * (x+s-J.r)) * (labelMean v f * labelMean w g) by
      unfold Tile.len;ring]
  exact window_bound hD H.hv H.hw F G hW h1 h2
    (mul_le_mul_of_nonneg_left (sub_le_sub_left J.ord _) h.le)

lemma fixed_error (H : Placement k M v w I J)
    (hD : 0 < D) (F : Labels D v f) (G : Labels D w g)
    (hW : 0 < W) (hu : W ≤ pitch v w) (hs : spanCost k M v w + |s| * pitch v w ≤ W)
    (hs' : |s| ≤ 1/8) :
    |joint v w f g I J s - I.massAt v f * J.massAt w g| ≤
      (v.gcd w:ℝ)*I.len*windowCost D v w W := by
  rw [joint_eq H.hv H.hw H.mpos H.hk H.left H.right hs',
    massAt_pair I J H.hv H.hw,← mul_sub,abs_mul,abs_of_pos H.gpos,
    slice_spread,mul_assoc]
  exact mul_le_mul_of_nonneg_left (avg_error I.ord ((slice_tame ..).band ..)
    fun _ hx => fixed_slice_error H hD F G hW hu hs hx) H.gpos.le

lemma fixed_min_error (H : Placement k M v w I J)
    (hD : 0 < D) (F : Labels D v f) (G : Labels D w g)
    (hW : 0 < W) (hu : W ≤ pitch v w) (hs : spanCost k M v w + |s| * pitch v w ≤ W)
    (hs' : |s| ≤ 1/8) :
    |joint v w f g I J s - I.massAt v f * J.massAt w g| ≤
      (v.gcd w:ℝ)*min I.len J.len*windowCost D v w W := by
  rcases le_total I.len J.len with h|h
  · rw [min_eq_left h]
    exact fixed_error H hD F G hW hu hs hs'
  have hf : spanCost k M w v = spanCost k M v w := by
    simp only [spanCost,high,max_comm (red w v)]
  rw [min_eq_right h,joint_swap,windowCost_flip,mul_comm (I.massAt v f),Nat.gcd_comm]
  exact fixed_error H.swap hD G F hW (by rwa [pitch_swap])
    (by rwa [abs_neg,pitch_swap,hf]) (by rwa [abs_neg])

end Runner
