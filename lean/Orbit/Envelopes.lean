import Orbit.Patterns

noncomputable section
open Finset
namespace Runner
namespace Tile
variable {I J K : Tile} {k M η T s : ℝ} {v : ℕ}

lemma Inside.len_le (h : I.Inside J) : J.len ≤ I.len := sub_le_sub h.2 h.1
lemma Inside.fits (h : I.Inside J) (g : I.fits k M v) : J.fits k M v :=
  ⟨g.1.trans h.1,h.2.trans g.2⟩
lemma Inside.trans (h : I.Inside J) (g : J.Inside K) : I.Inside K :=
  ⟨h.1.trans g.1,g.2.trans h.2⟩
lemma Inside.refl (I : Tile) : I.Inside I := ⟨le_rfl,le_rfl⟩

lemma test_bit (I : Tile) (x : ℝ) : I.test x = 0 ∨ I.test x = 1 := chi_cases ..
lemma test_nn (I : Tile) (x : ℝ) : 0 ≤ I.test x := by
  rcases I.test_bit x with h|h <;> simp [h]
lemma test_le (I : Tile) (x : ℝ) : I.test x ≤ 1 := by
  rcases I.test_bit x with h|h <;> simp [h]
lemma Inside.test (h : I.Inside J) (x : ℝ) : J.test x ≤ I.test x := by
  by_cases g : x ∈ J.periodized
  · obtain ⟨m,a,b⟩ := g
    have he : x ∈ I.periodized := ⟨m,h.1.trans a,b.trans_le h.2⟩
    exact (J.test_le x).trans (chi_pos he).ge
  exact (chi_out g).le.trans (I.test_nn x)

lemma part_close (I : Tile) (H : Step η T) (h : s ∈ Set.Icc T (stopAt η T)) :
    |I.partLen s-I.partLen T| ≤ η*I.len := by
  rcases le_total I.len T with hl|hl
  · rw [I.part_full hl,I.part_full (hl.trans h.1),sub_self,abs_zero]
    exact mul_nonneg H.ep.le I.len_nn
  rw [I.part_of_pos H.pos.le,I.part_of_pos (H.pos.le.trans h.1)]
  apply le_trans (abs_min_sub_min_le_max ..)
  rw [max_le_iff,abs_of_nonneg (sub_nonneg.mpr h.1),sub_self,abs_zero]
  exact ⟨(sub_le_sub h.2 (le_refl T)).trans (by
    rw [Step.diff]
    exact mul_le_mul_of_nonneg_left hl H.ep.le),mul_nonneg H.ep.le I.len_nn⟩

lemma patch_close (I : Tile) (H : Step η T) (h : s ∈ Set.Icc T (stopAt η T)) (i : Mark) :
    |(I.patch s i).l - (I.patch T i).l| ≤ η*I.len ∧
    |(I.patch s i).r - (I.patch T i).r| ≤ η*I.len := by
  have h0 := I.part_close H h
  have h1 : |I.front s - I.front T| ≤ η*I.len := by
    rw [front,front,add_sub_add_left_eq_sub];exact h0
  have h2 : |I.back s - I.back T| ≤ η*I.len := by
    rw [back,back,sub_sub_sub_cancel_left,abs_sub_comm];exact h0
  have h3 := (abs_min_sub_min_le_max ..).trans (max_le h1 h2)
  have h4 := (abs_max_sub_max_le_max ..).trans (max_le h1 h2)
  have h5 := mul_nonneg H.ep.le I.len_nn
  cases i <;> simp only [patch,sub_self,abs_zero] <;> exact ⟨by assumption,by assumption⟩

def expand (I J : Tile) (r : ℝ) : Tile :=
  let u := max I.l (J.l-r)
  ⟨u,max u (min I.r (J.r+r)),le_max_left ..⟩

def contractBy (J : Tile) (r : ℝ) : Tile :=
  let u := min J.r (J.l+r)
  ⟨u,max u (J.r-r),le_max_left ..⟩

variable {r : ℝ}
lemma expand_inside (h : I.Inside J) (hr : 0 ≤ r) : I.Inside (I.expand J r) :=
  ⟨le_max_left ..,max_le (max_le I.ord ((sub_le_self _ hr).trans (J.ord.trans h.2)))
    (min_le_left ..)⟩
lemma contract_inside (J : Tile) (hr : 0 ≤ r) : J.Inside (J.contractBy r) :=
  ⟨le_min J.ord (le_add_of_nonneg_right hr),
    max_le (min_le_left ..) (sub_le_self _ hr)⟩

lemma expand_width (I J : Tile) (hr : 0 ≤ r) :
    (I.expand J r).len ≤ J.len + 2*r := by
  unfold expand len;dsimp only
  rw [sub_le_iff_le_add,max_le_iff]
  constructor
  · linarith [J.ord]
  linarith [min_le_right I.r (J.r+r),le_max_right I.l (J.l-r)]
lemma contract_width (J : Tile) (r : ℝ) :
    J.len ≤ (J.contractBy r).len + 2*r := by
  unfold contractBy len;dsimp only
  linarith [min_le_right J.r (J.l+r),le_max_right (min J.r (J.l+r)) (J.r-r)]

lemma expand_covers (h : I.Inside K)
    (hl : |K.l-J.l| ≤ r) (hu : |K.r-J.r| ≤ r) :
    (I.expand J r).Inside K :=
  ⟨max_le h.1 (by linarith [(abs_le.mp hl).1]),le_max_of_le_right
    (le_min h.2 (by linarith [(abs_le.mp hu).2]))⟩

lemma contract_covered (hl : |K.l-J.l| ≤ r) (hu : |K.r-J.r| ≤ r) (x : ℝ) :
    (J.contractBy r).test x ≤ K.test x := by
  by_cases h : x ∈ (J.contractBy r).periodized
  · obtain ⟨m,a,b⟩ := h
    simp only [contractBy,lt_max_iff] at a b
    have h1 := b.resolve_left (not_lt_of_ge a)
    have e : J.l+r < J.r := by
      rcases le_total J.r (J.l+r) with g|g
      · rw [min_eq_left g] at a
        linarith [(abs_le.mp hl).1,(abs_le.mp hl).2]
      rw [min_eq_right g] at a
      linarith [(abs_le.mp hl).1,(abs_le.mp hl).2]
    rw [min_eq_right e.le] at a
    have he : x ∈ K.periodized :=
      ⟨m,by linarith [(abs_le.mp hl).2],by linarith [(abs_le.mp hu).1]⟩
    exact ((J.contractBy r).test_le x).trans (chi_pos he).ge
  exact (chi_out h).le.trans (K.test_nn x)

end Tile
end Runner
