import Orbit.Decorrelate

noncomputable section
open Finset
namespace Runner

/-- The six nonempty occupancy patterns in time order. -/
inductive Mark where
  | first | solo | last | early | late | full
  deriving DecidableEq

open Mark
def six : Finset Mark := {first,solo,last,early,late,full}

lemma in_six (i : Mark) : i ∈ six := by cases i <;> simp [six]
lemma sum_six {A : Type*} [AddCommMonoid A] (f : Mark → A) :
    ∑ i ∈ six, f i = f first + (f solo + (f last + (f early + (f late + f full)))) := by
  simp [six]

def markTime : Mark → ℝ
  | first => -1
  | last => 1
  | _ => 0

lemma markTimes (i j : Mark) : |markTime j - markTime i| ≤ 2 := by
  cases i <;> cases j <;> norm_num [markTime]

namespace Tile
variable (I : Tile)

def partLen (s : ℝ) := min (max s 0) I.len
lemma part_nn (s : ℝ) : 0 ≤ I.partLen s :=
  le_min (le_max_right ..) I.len_nn
lemma part_le (s : ℝ) : I.partLen s ≤ I.len := min_le_right ..
lemma part_of_pos {s : ℝ} (hs : 0 ≤ s) : I.partLen s = min s I.len := by
  rw [partLen,max_eq_left hs]
lemma part_zero : I.partLen 0 = 0 := by simp [partLen,min_eq_left I.len_nn]
lemma part_full {s : ℝ} (h : I.len ≤ s) : I.partLen s = I.len :=
  min_eq_right (h.trans (le_max_left ..))

def front (s : ℝ) := I.l + I.partLen s
def back (s : ℝ) := I.r - I.partLen s

lemma left_front (s : ℝ) : I.l ≤ I.front s := le_add_of_nonneg_right (I.part_nn s)
lemma front_right (s : ℝ) : I.front s ≤ I.r := by
  rw [front];linarith [show I.partLen s ≤ I.r-I.l from I.part_le s]
lemma left_back (s : ℝ) : I.l ≤ I.back s := by
  rw [back];linarith [show I.partLen s ≤ I.r-I.l from I.part_le s]
lemma back_right (s : ℝ) : I.back s ≤ I.r := sub_le_self _ (I.part_nn s)

def patch (s : ℝ) : Mark → Tile
  | first => ⟨I.back s,I.r,I.back_right s⟩
  | solo => ⟨min (I.front s) (I.back s),I.front s,min_le_left ..⟩
  | last => ⟨I.l,I.front s,I.left_front s⟩
  | early => ⟨max (I.front s) (I.back s),I.r,max_le (I.front_right s) (I.back_right s)⟩
  | late => ⟨I.l,min (I.front s) (I.back s),le_min (I.left_front s) (I.left_back s)⟩
  | full => ⟨I.front s,max (I.front s) (I.back s),le_max_left ..⟩

def Inside (J : Tile) := I.l ≤ J.l ∧ J.r ≤ I.r
lemma patch_inside (s : ℝ) (i : Mark) : I.Inside (I.patch s i) := by
  cases i <;> simp only [Inside,patch,le_min_iff,max_le_iff,min_le_iff,le_max_iff] <;>
    have := I.left_front s <;> have := I.front_right s <;>
    have := I.left_back s <;> have := I.back_right s <;> grind

def tripleLen (s : ℝ) := max (I.len - 2*I.partLen s) 0

def coefficient (i : Mark) (l t r : ℝ) : ℝ :=
  match i with
  | first | last => t
  | solo => 2*t-l+r
  | early | late => l-t-r
  | full => r

lemma patch_len (s : ℝ) (i : Mark) :
    (I.patch s i).len = coefficient i I.len (I.partLen s) (I.tripleLen s) := by
  rcases le_total (I.front s) (I.back s) with h|h
  · have hr : 0 ≤ I.len-2*I.partLen s := by
      unfold front back at h
      unfold len
      linarith
    cases i <;> simp only [coefficient,patch,tripleLen,max_eq_left hr,
      min_eq_left h,max_eq_right h] <;> simp only [len,front,back] <;> ring
  have hr : I.len-2*I.partLen s ≤ 0 := by
    unfold front back at h
    unfold len
    linarith
  cases i <;> simp only [coefficient,patch,tripleLen,max_eq_right hr,
    min_eq_right h,max_eq_left h] <;> simp only [len,front,back] <;> ring
end Tile
end Runner
