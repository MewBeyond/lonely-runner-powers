import Orbit.LiftIndex

noncomputable section
open Finset
namespace Runner

variable {v w n m : ℕ} {x k M s : ℝ} {I J : Tile}

lemma near_offset {z : ℤ} (hx : |x| ≤ 1/64) (hs : |s| ≤ 1/8)
    (hy : |x+s-offset v w z| ≤ 1/64) : |offset v w z| < 1 := by
  rw [abs_lt]
  rw [abs_le] at hx hs hy
  constructor <;> linarith

lemma offset_eq {j : ℤ} (hv : 0 < v) (hw : 0 < w) (s x : ℝ) :
    x+s-offset v w (liftIndex v w n m j) = site v n + x + s - site w m - j := by
  rw [offset_lift hv hw];ring

lemma lift_distinct (hv : 0 < v) (hw : 0 < w) (hn : n ∈ range v) (hm : m ∈ range w)
    (hM : 0 < M) (hk : 32*M ≤ k) (hJ : J.fits k M w) (hx : |x| ≤ 1/64) (hs : |s| ≤ 1/8) :
    bit (site v n ≠ site w m) * J.test (site v n+x+s-site w m) =
      ∑ z ∈ labelSet (pitch v w), bit (aligned v w n m z)*J.bar (x+s-offset v w z) := by
  let u := site v n+x+s-site w m
  have near (z : ℤ) (h : x+s-offset v w z ∈ J.line) : |offset v w z| < 1 :=
    near_offset hx hs (hJ.abs hw hM hk ⟨h.1,h.2.le⟩)
  by_cases h : site v n ≠ site w m ∧ u ∈ J.periodized
  · obtain ⟨he,j,hj⟩ := h
    let z := liftIndex v w n m j
    have hz : x+s-offset v w z ∈ J.line := by rw [offset_eq hv hw];exact hj
    have h0 : z ≠ 0 := by
      intro h
      have e := offset_lift hv hw n m j
      rw [show liftIndex v w n m j = 0 from h,offset,Int.cast_zero,zero_div] at e
      exact he (site_equal hn hm e.symm)
    have hp := near_index hv hw h0 (near z hz)
    rw [sum_eq_single_of_mem z hp]
    · rw [bit_on he,Tile.test,chi_pos (show u ∈ J.periodized from ⟨_,hj⟩),
        bit_on (aligned_lift ..),Tile.bar,chi_pos hz]
    intro y _ hy
    by_cases g : aligned v w n m y
    · obtain ⟨i,rfl⟩ := aligned_eq.mp g
      have hg : x+s-offset v w (liftIndex v w n m i) ∉ J.line := by
        rw [offset_eq hv hw]
        intro hi
        have e := Tile.shift_unique (hJ.short hw hM hk) hi hj
        exact hy (congrArg _ e)
      rw [Tile.bar,chi_out hg,mul_zero]
    rw [bit_off g,zero_mul]
  have e : bit (site v n ≠ site w m) * J.test u = 0 := by
    by_cases g : site v n ≠ site w m
    · rw [Tile.test,chi_out (show u ∉ J.periodized from fun a => h ⟨g,a⟩),mul_zero]
    rw [bit_off g,zero_mul]
  rw [e]
  symm
  refine sum_eq_zero fun z hz => ?_
  by_cases g : aligned v w n m z
  · have hu : x+s-offset v w z ∉ J.line := by
      intro hu
      have ht := off_diagonal hv hw g (near z hu) (labelSet_mem.mp hz).1
      obtain ⟨j,rfl⟩ := aligned_eq.mp g
      rw [offset_eq hv hw] at hu
      exact h ⟨ht,j,hu⟩
    rw [Tile.bar,chi_out hu,mul_zero]
  rw [bit_off g,zero_mul]

end Runner
