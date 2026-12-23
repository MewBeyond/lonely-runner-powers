import Orbit.ThreeTimes

noncomputable section
open Finset
namespace Runner
namespace Tile
open Mark

variable {I J : Tile} {x s : ℝ}

def moved (I : Tile) (u : ℝ) : Tile := ⟨I.l+u,I.r+u,add_le_add_right I.ord u⟩

lemma test_moved (I : Tile) (u x : ℝ) : (I.moved u).test x = I.test (x-u) := by
  rw [test_eq,test_eq]
  congr 1
  apply propext
  refine exists_congr fun j => ?_
  simp only [line,Set.mem_Ico,moved]
  constructor <;> intro h <;> constructor <;> linarith

lemma apart (h1 : I.r ≤ J.l) (h2 : J.r ≤ I.l+1) (x : ℝ) :
    I.test x + J.test x ≤ 1 := by
  by_cases h : x ∈ I.periodized
  · have he : J.test x = 0 := chi_out (separated h1 h2 h)
    rw [he,add_zero]; exact I.test_le _
  have he : I.test x = 0 := chi_out h
  rw [he,zero_add];exact J.test_le _

lemma outside (hs : 0 ≤ s) (h : I.len+2*s ≤ 1) (x : ℝ) :
    I.tick s x last + I.test x + I.tick s x first ≤ 1 := by
  let L := (I.patch s last).moved (-s)
  let R := (I.patch s first).moved s
  have hl : L.r ≤ I.l := by
    simp only [L,moved,patch,front,I.part_of_pos hs]
    linarith [min_le_left s I.len]
  have hr : I.r ≤ R.l := by
    simp only [R,moved,patch,back,I.part_of_pos hs]
    linarith [min_le_left s I.len]
  have he : R.r ≤ L.l+1 := by
    simp only [R,L,moved,patch]
    unfold len at h; linarith
  have h1 := apart hl (hr.trans (R.ord.trans he)) x
  have h2 := apart hr (he.trans (add_le_add_right (L.ord.trans hl) _)) x
  have h3 := apart (hl.trans (I.ord.trans hr)) he x
  have e : L.test x = I.tick s x last := by
    rw [tick,markTime,one_mul];unfold L;rw [test_moved,sub_neg_eq_add]
  have e' : R.test x = I.tick s x first := by
    rw [tick,markTime,neg_one_mul];unfold R;rw [test_moved,sub_eq_add_neg]
  rw [← e,← e']
  rcases I.test_bit x with g|g
  · rw [g,add_zero];exact h3
  linarith

lemma tick_bit (I : Tile) (s x : ℝ) (i : Mark) :
    I.tick s x i = 0 ∨ I.tick s x i = 1 := test_bit ..
lemma tick_nn (I : Tile) (s x : ℝ) (i : Mark) : 0 ≤ I.tick s x i := test_nn ..
lemma tick_total (hs : 0 ≤ s) (h : I.len+2*s ≤ 1) (x : ℝ) :
    ∑ i ∈ six, I.tick s x i ≤ 1 := by
  have e := outside hs h x
  rw [middle_time (by linarith : I.len ≤ 1) s] at e
  rw [sum_six];linarith only [e]

end Tile
end Runner
