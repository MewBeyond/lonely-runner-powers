import Orbit.Patterns
import Orbit.Envelopes

noncomputable section
open Finset
namespace Runner
namespace Tile
variable {I J K : Tile} {x s : ℝ}

lemma test_eq (I : Tile) (x : ℝ) : I.test x = bit (x ∈ I.periodized) := by
  by_cases h : x ∈ I.periodized
  · exact (chi_pos h).trans (bit_on h).symm
  exact (chi_out h).trans (bit_off h).symm

lemma separated (h1 : I.r ≤ J.l) (h2 : J.r ≤ I.l+1)
    (hi : x ∈ I.periodized) (hj : x ∈ J.periodized) : False := by
  obtain ⟨m,a,b⟩ := hi
  obtain ⟨n,c,d⟩ := hj
  have g : (n:ℝ) < m := by linarith
  have h : (m:ℝ) < n+1 := by linarith
  have hu : n < m := by exact_mod_cast g
  have hv : m < n+1 := by exact_mod_cast h
  omega

lemma chop (h : I.len ≤ 1) (hl : J.l = I.l) (hm : J.r = K.l)
    (hr : K.r = I.r) (x : ℝ) :
    I.test x = J.test x + K.test x := by
  have e : x ∈ I.periodized ↔ x ∈ J.periodized ∨ x ∈ K.periodized := by
    constructor
    · rintro ⟨m,a,b⟩
      rcases lt_or_ge (x-m) J.r with g|g
      · exact .inl ⟨m,hl.le.trans a,g⟩
      exact .inr ⟨m,hm.ge.trans g,b.trans_le hr.ge⟩
    rintro (⟨m,a,b⟩|⟨m,a,b⟩)
    · exact ⟨m,hl.ge.trans a,b.trans_le (hm.le.trans (K.ord.trans hr.le))⟩
    exact ⟨m,hl.ge.trans (J.ord.trans (hm.le.trans a)),b.trans_le hr.le⟩
  have h2 : K.r ≤ J.l+1 := by unfold len at h;linarith
  rw [test_eq,test_eq,test_eq,e]
  by_cases h1 : x ∈ J.periodized
  · have g := separated hm.le h2 h1
    rw [bit_on (Or.inl h1),bit_on h1,bit_off g,add_zero]
  rw [bit_off h1,zero_add,or_iff_right h1]

def before (I : Tile) (s : ℝ) : Tile := ⟨I.l,I.back s,I.left_back s⟩
def after (I : Tile) (s : ℝ) : Tile := ⟨I.front s,I.r,I.front_right s⟩

lemma before_len (I : Tile) (s : ℝ) : (I.before s).len ≤ I.len :=
  Inside.len_le ⟨le_rfl,I.back_right _⟩
lemma after_len (I : Tile) (s : ℝ) : (I.after s).len ≤ I.len :=
  Inside.len_le ⟨I.left_front _,le_rfl⟩

lemma slide_before (I : Tile) (hs : 0 ≤ s) (x : ℝ) :
    (I.before s).test (x-s) = (I.after s).test x := by
  have h : x-s ∈ (I.before s).periodized ↔ x ∈ (I.after s).periodized := by
    refine exists_congr fun j => ?_
    simp only [before,after,line,Set.mem_Ico,front,back,I.part_of_pos hs]
    rcases le_total s I.len with h|h
    · rw [min_eq_left h]
      constructor <;> intro g <;> constructor <;> linarith
    rw [min_eq_right h,len]
    constructor <;> intro g <;> linarith
  rw [test_eq,test_eq,h]

lemma slide_after (I : Tile) (hs : 0 ≤ s) (x : ℝ) :
    (I.after s).test (x+s) = (I.before s).test x := by
  simpa only [add_sub_cancel_right] using (I.slide_before hs (x+s)).symm

end Tile
end Runner
