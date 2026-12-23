import Orbit.TileFits

noncomputable section
open Finset
namespace Runner

def labelSet (Q : ℕ) := (Icc (-(Q:ℤ)) (Q:ℤ)).erase 0
def liftIndex (v w n m : ℕ) (j : ℤ) :=
  (pitch v w:ℤ)*j + ↑(red v w*m) - ↑(red w v*n)
def offset (v w : ℕ) (z : ℤ) := (z:ℝ)/pitch v w

variable {v w n m Q : ℕ} {z j : ℤ} {x : ℝ}

lemma labelSet_mem : z ∈ labelSet Q ↔ z ≠ 0 ∧ |(z:ℝ)| ≤ Q := by
  rw [labelSet,mem_erase,mem_Icc,abs_le]
  norm_cast

lemma aligned_eq : aligned v w n m z ↔ ∃ j, z = liftIndex v w n m j := by
  unfold aligned liftIndex
  constructor
  · rintro ⟨j,e⟩
    exact ⟨j,by linarith⟩
  rintro ⟨j,rfl⟩
  exact ⟨j,by ring⟩

lemma aligned_lift (v w n m : ℕ) (j : ℤ) :
    aligned v w n m (liftIndex v w n m j) := aligned_eq.mpr ⟨j,rfl⟩

lemma offset_lift (hv : 0 < v) (hw : 0 < w) (n m : ℕ) (j : ℤ) :
    offset v w (liftIndex v w n m j) = site w m - site v n + j := by
  have h0 := pitch_pos hv hw
  have he : (pitch v w:ℝ) = (w:ℝ)*red v w := by
    rw [pitch_swap, pitch,Nat.cast_mul]
  have he' : (pitch v w:ℝ) = (v:ℝ)*red w v := by rw [pitch,Nat.cast_mul]
  have h1 : site w m * pitch v w = (red v w:ℝ)*m := by rw [he,site];field_simp
  have h2 : site v n * pitch v w = (red w v:ℝ)*n := by rw [he',site];field_simp
  rw [offset,div_eq_iff (by positivity)]
  unfold liftIndex
  push_cast
  linarith only [h1,h2]

lemma site_equal (hn : n ∈ range v) (hm : m ∈ range w)
    (h : site w m - site v n + j = 0) : site v n = site w m := by
  obtain ⟨l,r⟩ := site_unit hn
  obtain ⟨l',r'⟩ := site_unit hm
  have h1 : (-1:ℝ) < j := by linarith
  have h2 : (j:ℝ) < 1 := by linarith
  have hu : (-1:ℤ) < j := by exact_mod_cast h1
  have hv : j < 1 := by exact_mod_cast h2
  have he : j = 0 := by omega
  rw [he,Int.cast_zero] at h
  linarith

lemma near_index (hv : 0 < v) (hw : 0 < w) (h : z ≠ 0) (g : |offset v w z| < 1) :
    z ∈ labelSet (pitch v w) := by
  apply labelSet_mem.mpr
  have h0 : (0:ℝ) < pitch v w := by exact_mod_cast pitch_pos hv hw
  rw [offset,abs_div,abs_of_pos h0,div_lt_one h0] at g
  exact ⟨h,g.le⟩

lemma off_diagonal (hv : 0 < v) (hw : 0 < w)
    (h : aligned v w n m z) (g : |offset v w z| < 1) (hz : z ≠ 0) :
    site v n ≠ site w m := by
  obtain ⟨j,rfl⟩ := aligned_eq.mp h
  intro e
  rw [offset_lift hv hw, e,sub_self,zero_add] at g
  have hg : |j| < (1:ℤ) := by exact_mod_cast g
  have he : j = 0 := by rw [abs_lt] at hg;omega
  have h1 := offset_lift hv hw n m j
  rw [e,sub_self,zero_add,he,Int.cast_zero] at h1
  rw [he] at hz
  have h0 := pitch_pos hv hw
  have hu : (liftIndex v w n m 0:ℝ) = 0 :=
    (div_eq_zero_iff.mp h1).resolve_right (by positivity)
  exact hz (by exact_mod_cast hu)
end Runner
