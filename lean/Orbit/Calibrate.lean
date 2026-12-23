import Orbit.Occupancy

/-! Choose the middle observation time by continuity of the mass cut
from the ends. Keep the triple-overlap mass as a free parameter. -/

noncomputable section
open Finset
namespace Runner
open Mark

variable {D : ℕ} {S : Finset ℕ} {f : Panel} {I : Schedule} {k M T η z : ℝ}

def endsMass (S : Finset ℕ) (f : Panel) (I : Schedule) (s : ℝ) :=
  ∑ z ∈ slots S, light f z * (I z.1).partLen s

def innerMass (S : Finset ℕ) (f : Panel) (I : Schedule) (s : ℝ) :=
  ∑ z ∈ slots S, light f z * (I z.1).tripleLen s

lemma Layout.calibrate (L : Layout D S k M f I) (hs : PosSet S)
    (hm : 0 < M) (hk : 32*M ≤ k) :
    ∃ T : ℝ, 0 < T ∧ T ≤ 1/32 ∧ endsMass S f I T = 3*totalMass S f I/5 := by
  have ha : endsMass S f I 0 = 0 := by simp [endsMass,Tile.part_zero]
  have hb : endsMass S f I (1/32) = totalMass S f I := by
    rw [totalMass_eq]
    refine sum_congr rfl fun z hz => congrArg (light f z * ·) (Tile.part_full _ ?_)
    have hu := (mem_slots.mp hz).1
    have g := (L.fit _ hu).small (hs _ hu) hm hk
    obtain ⟨u,v⟩ := L.fit _ hu
    rw [neg_div] at u
    unfold Tile.len
    linarith
  rcases (L.mass_nn I).eq_or_lt with h|h
  · exact ⟨1/32,by norm_num,le_rfl,by rw [hb,← h];ring⟩
  have hc : Continuous (endsMass S f I) := by
    unfold endsMass Tile.partLen
    fun_prop
  have hab : (0:ℝ) ≤ 1/32 := by norm_num
  obtain ⟨T,hT,hg⟩ := intermediate_value_Icc hab hc.continuousOn
    (show 3*totalMass S f I/5 ∈ Set.Icc _ _ from ⟨by linarith,by linarith⟩)
  refine ⟨T,hT.1.lt_of_ne ?_,hT.2,hg⟩
  intro e
  rw [← e,ha] at hg
  linarith

lemma Layout.triple_range (L : Layout D S k M f I)
    (ht : endsMass S f I T = 3*totalMass S f I/5) :
    ∃ z : ℝ, 0 ≤ z ∧ z ≤ 20 ∧ innerMass S f I T = totalMass S f I*z/50 := by
  have h0 : 0 ≤ innerMass S f I T :=
    sum_nonneg fun _ g => mul_nonneg (L.light_nn g) (le_max_right ..)
  have h1 : innerMass S f I T ≤ totalMass S f I - endsMass S f I T := by
    rw [totalMass_eq,endsMass,← sum_sub_distrib]
    refine sum_le_sum fun i g => ?_
    rw [← mul_sub]
    apply mul_le_mul_of_nonneg_left _ (L.light_nn g)
    exact max_le (by linarith only [(I i.1).part_nn T]) (sub_nonneg.mpr ((I i.1).part_le _))
  rcases (L.mass_nn I).eq_or_lt with h|h
  · exact ⟨0,le_rfl,by norm_num,by linarith⟩
  exact ⟨50*innerMass S f I T/totalMass S f I,by positivity,
    (div_le_iff₀ h).mpr (by linarith),by field_simp⟩

def profileVec (z : ℝ) : Mark → ℝ
  | first | last => 30
  | solo => 10+z
  | early | late => 20-z
  | full => z

lemma mass_by_piece (S : Finset ℕ) (f : Panel) (I : Schedule) (T : ℝ) (i : Mark) :
    targetMass S f I T i =
      Tile.coefficient i (totalMass S f I) (endsMass S f I T) (innerMass S f I T) := by
  rw [targetMass,totalMass_eq,totalMass_eq]
  cases i <;>
    simp only [patchAt,Tile.patch_len,Tile.coefficient,endsMass,innerMass,
      mul_sub,mul_add,sum_add_distrib,sum_sub_distrib,mul_sum]
  all_goals simp only [mul_left_comm _ (2:ℝ)]

lemma profile_formula (ht : endsMass S f I T = 3*totalMass S f I/5)
    (hz : innerMass S f I T = totalMass S f I*z/50) (i : Mark) :
    targetMass S f I T i = totalMass S f I*profileVec z i/50 := by
  rw [mass_by_piece,ht,hz]
  cases i <;> simp only [Tile.coefficient,profileVec] <;> ring

lemma profile_total (z : ℝ) :
    ∑ i ∈ six, profileVec z i = 110 := by
  rw [sum_six];simp only [profileVec];ring

end Runner
