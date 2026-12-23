import Orbit.Chop

noncomputable section
open Finset
namespace Runner
namespace Tile
open Mark
variable {I : Tile} {s : ℝ}

def tick (I : Tile) (s x : ℝ) (i : Mark) :=
  (I.patch s i).test (x+markTime i*s)

lemma before_test (h : I.len ≤ 1) (s x : ℝ) :
    (I.before s).test x = I.tick s x late + I.tick s x full := by
  have g := (I.before_len s).trans h
  rcases le_total (I.front s) (I.back s) with e|e
  · simp only [tick,markTime,zero_mul,add_zero]
    exact chop (J:=I.patch s late) (K:=I.patch s full) g rfl (min_eq_left e) (max_eq_right e) x
  simp only [tick,markTime,zero_mul,add_zero]
  have h1 : I.before s = I.patch s late := by
    simp [before,patch,min_eq_right e]
  have h2 : (I.patch s full).test x = 0 := by
    apply chi_out
    rintro ⟨j,a,b⟩
    exact (not_lt_of_ge a) (b.trans_eq (max_eq_left e))
  rw [h1,h2,add_zero]

lemma after_test (h : I.len ≤ 1) (s x : ℝ) :
    (I.after s).test x = I.tick s x full + I.tick s x early := by
  simp only [tick,markTime,zero_mul,add_zero]
  exact chop (J:=I.patch s full) (K:=I.patch s early) ((I.after_len s).trans h) rfl rfl rfl x

lemma first_time (h : I.len ≤ 1) (hs : 0 ≤ s) (x : ℝ) :
    I.test (x-s) = I.tick s x first + I.tick s x early + I.tick s x full := by
  have e : I.test (x-s) = (I.before s).test (x-s) + (I.patch s first).test (x-s) :=
    chop (J:=I.before s) (K:=I.patch s first) h rfl rfl rfl _
  have g : I.tick s x first = (I.patch s first).test (x-s) := by
    rw [tick,markTime,neg_one_mul,sub_eq_add_neg]
  rw [e,I.slide_before hs,after_test h,g];ring

lemma last_time (h : I.len ≤ 1) (hs : 0 ≤ s) (x : ℝ) :
    I.test (x+s) = I.tick s x last + I.tick s x late + I.tick s x full := by
  have e : I.test (x+s) = (I.patch s last).test (x+s) + (I.after s).test (x+s) :=
    chop (J:=I.patch s last) (K:=I.after s) h rfl rfl rfl _
  have g : I.tick s x last = (I.patch s last).test (x+s) := by
    rw [tick,markTime,one_mul]
  rw [e,I.slide_after hs,before_test h,g];ring

lemma middle_time (h : I.len ≤ 1) (s x : ℝ) :
    I.test x = I.tick s x solo + I.tick s x early + I.tick s x late + I.tick s x full := by
  have e : I.test x = (I.patch s last).test x + (I.after s).test x :=
    chop (J:=I.patch s last) (K:=I.after s) h rfl rfl rfl _
  have g : (I.patch s last).test x = I.tick s x late + I.tick s x solo := by
    simp only [tick,markTime,zero_mul,add_zero]
    exact chop (J:=I.patch s late) (K:=I.patch s solo) ((I.patch_inside s last).len_le.trans h) rfl rfl rfl x
  rw [e,g,after_test h];ring

end Tile
end Runner
