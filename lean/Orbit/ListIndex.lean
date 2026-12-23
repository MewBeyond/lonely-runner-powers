import Orbit.Coordinates

noncomputable section
open Finset
namespace Runner
/-- One-based index in the ordered finite set. -/
def indexOf (S : Finset ℕ) (i : ℕ) := (S.filter (· ≤ i)).card

variable {S : Finset ℕ} {i j : ℕ}

lemma indexOf_mono (S : Finset ℕ) : Monotone (indexOf S) := by
  intro i j he
  apply card_le_card
  intro n hn
  obtain ⟨h,g⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨h,g.trans he⟩

lemma indexOf_lt (hj : j ∈ S) (he : i < j) : indexOf S i < indexOf S j := by
  apply card_lt_card
  refine ⟨?_,fun e => he.not_ge (mem_filter.mp (e (mem_filter.mpr ⟨hj,le_rfl⟩))).2⟩
  intro n hn
  obtain ⟨h,g⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨h,g.trans he.le⟩

lemma indexOf_inj (S : Finset ℕ) : Set.InjOn (indexOf S) ↑S := by
  intro i hi j hj e
  exact le_antisymm (le_of_not_gt fun h => (indexOf_lt hi h).ne e.symm)
    (le_of_not_gt fun h => (indexOf_lt hj h).ne e)

lemma indexOf_range (hi : i ∈ S) : indexOf S i ∈ Icc 1 S.card :=
  mem_Icc.mpr ⟨card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,le_rfl⟩⟩,card_le_card (filter_subset ..)⟩

lemma indexOf_le (hs : PosSet S) (i : ℕ) : indexOf S i ≤ i := by
  have hh : S.filter (· ≤ i) ⊆ Icc 1 i := by
    intro j hj
    obtain ⟨h,g⟩ := mem_filter.mp hj
    exact mem_Icc.mpr ⟨hs _ h,g⟩
  simpa only [Nat.card_Icc,Nat.add_sub_cancel,indexOf] using card_le_card hh

end Runner
