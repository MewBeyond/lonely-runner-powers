import Orbit.Turn

noncomputable section
open Finset
namespace Runner
open MeasureTheory

/-- All translates by whole turns, with closed endpoints. -/
def arc (a b : ℝ) : Set ℝ := {t | ∃ m : ℤ, a ≤ t-m ∧ t-m ≤ b}

variable {a b c d t : ℝ}

lemma arc_meas (a b : ℝ) : MeasurableSet (arc a b) := by
  have e : arc a b = ⋃ m : ℤ, Set.Icc (a+m) (b+m) := by
    ext t
    simp only [arc,Set.mem_setOf_eq,Set.mem_iUnion,Set.mem_Icc,le_sub_iff_add_le,sub_le_iff_le_add]
  rw [e]
  exact MeasurableSet.iUnion fun _ => measurableSet_Icc

lemma arc_per (a b : ℝ) : Function.Periodic (chi (arc a b)) 1 := by
  intro t
  have e : t+1 ∈ arc a b ↔ t ∈ arc a b := by
    constructor
    · rintro ⟨m,hm,h⟩
      exact ⟨m-1,by push_cast;linarith,by push_cast;linarith⟩
    rintro ⟨m,hm,h⟩
    exact ⟨m+1,by push_cast;linarith,by push_cast;linarith⟩
  by_cases h : t ∈ arc a b
  · rw [chi_pos h,chi_pos (e.mpr h)]
  rw [chi_out h,chi_out (mt e.mp h)]

lemma arc_slice (h : b ≤ a+1) :
    Set.Ioo a (a+1) ∩ arc a b = Set.Ioo a (a+1) ∩ Set.Icc a b := by
  ext t
  constructor
  · rintro ⟨⟨u,v⟩,m,hl,hr⟩
    have hm : m = 0 := by
      rcases lt_trichotomy m 0 with hm|hm|hm
      · have : (m:ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
        linarith
      · exact hm
      have : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
      linarith
    subst m
    simp only [Int.cast_zero,sub_zero] at hl hr
    exact ⟨⟨u,v⟩,hl,hr⟩
  rintro ⟨hu,hl,hr⟩
  exact ⟨hu,0,by simpa using hl,by simpa using hr⟩

lemma arc_len (h : b ≤ a+1) : area (arc a b) = max (b-a) 0 := by
  rw [area_interval (arc_meas ..) (arc_per a b) a,arc_slice h]
  refine le_antisymm ?_ ?_
  · refine le_trans (measureReal_mono (Set.inter_subset_right) (by simp [Real.volume_Icc])) ?_
    exact Real.volume_real_Icc.le
  rw [← Real.volume_real_Ioo (a:=a) (b:=b)]
  exact measureReal_mono (fun t ht => ⟨⟨ht.1,ht.2.trans_le h⟩,ht.1.le,ht.2.le⟩)
    (ne_of_lt (lt_of_le_of_lt (measure_mono Set.inter_subset_right) (by simp [Real.volume_Icc])))

lemma arc_upper (a b : ℝ) : area (arc a b) ≤ max (b-a) 0 := by
  rcases le_total b (a+1) with h|h
  · exact (arc_len h).le
  exact (area_le_one _).trans ((show 1 ≤ b-a by linarith).trans (le_max_left ..))

lemma arc_of_point (h : a ≤ t) (h' : t ≤ b) : t ∈ arc a b := by
  exact ⟨0,by simpa using h,by simpa using h'⟩

lemma arc_ball (x w : ℝ) (hw : 0 ≤ w) : area (arc (x-w) (x+w)) ≤ 2*w := by
  refine (arc_upper ..).trans ?_
  rw [max_le_iff]
  constructor <;> linarith

lemma arc_split (a b c : ℝ) : arc a c ⊆ arc a b ∪ arc b c := by
  rintro t ⟨m,u,v⟩
  rcases le_total (t-m) b with g|g
  · exact .inl ⟨m,u,g⟩
  exact .inr ⟨m,g,v⟩

end Runner
