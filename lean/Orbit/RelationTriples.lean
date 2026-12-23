import Orbit.RelationPairs

noncomputable section
open Finset
namespace Runner
namespace Trio

variable {i j l K N : ℕ} {q : Row}

lemma box_iff : q ∈ box K ↔ q.1 ∈ band K ∧ q.2.1 ∈ band K ∧ q.2.2 ∈ band K := by
  simp only [box,duoBox,mem_product]

lemma rows_mono (h : N ≤ K) : rows N i j l ⊆ rows K i j l := by
  intro q hq
  simp only [rows_iff,box_iff,band_nat] at *
  exact ⟨⟨hq.1.1.trans h,hq.1.2.1.trans h,hq.1.2.2.trans h⟩,hq.2⟩

def pos12 (q : Row₂) : Row := (q.1,q.2,0)
def pos13 (q : Row₂) : Row := (q.1,0,q.2)
def pos23 (q : Row₂) : Row := (0,q.1,q.2)

lemma flatten_rows (i j l N : ℕ) :
    allRows N i j l ⊆ rows N i j l ∪
      (twoRows N i j).image pos12 ∪ (twoRows N i l).image pos13 ∪
      (twoRows N j l).image pos23 := by
  rintro ⟨a,b,c⟩ h
  simp only [allRows,mem_returns,box_iff,dir] at h
  obtain ⟨hg,⟨ha,hb,hc⟩,he⟩ := h
  by_cases h1 : a=0
  · subst a
    rw [zero_mul,zero_add] at he
    exact mem_union_right _ (mem_image.mpr ⟨(b,c),two_iff.mpr
      ⟨fun g => hg (congrArg (fun q => ((0:ℤ),q)) g),⟨hb,hc⟩,he⟩,rfl⟩)
  apply mem_union_left
  by_cases h2 : b=0
  · subst b
    rw [zero_mul,add_zero] at he
    exact mem_union_right _ (mem_image.mpr ⟨(a,c),two_iff.mpr
      ⟨fun g => h1 (congrArg Prod.fst g),⟨ha,hc⟩,he⟩,rfl⟩)
  apply mem_union_left
  by_cases h3 : c=0
  · subst c
    rw [zero_mul,add_zero] at he
    exact mem_union_right _ (mem_image.mpr ⟨(a,b),two_iff.mpr
      ⟨fun g => h1 (congrArg Prod.fst g),⟨ha,hb⟩,he⟩,rfl⟩)
  exact mem_union_left _ (rows_iff.mpr ⟨box_iff.mpr ⟨ha,hb,hc⟩,⟨h1,h2,h3⟩,he⟩)

lemma all_count (hi : 0 < i) (hj : 0 < j) (hl : 0 < l) (h : N ≤ K) :
    ((allRows N i j l).card:ℝ) ≤ (rows K i j l).card + 2*K*(1/(high i j:ℝ)) +
      2*K*(1/(high i l:ℝ)) + 2*K*(1/(high j l:ℝ)) := by
  have a : (allRows N i j l).card ≤ (rows K i j l).card + (twoRows N i j).card +
      (twoRows N i l).card + (twoRows N j l).card := by
    refine (card_le_card (flatten_rows ..)).trans ?_
    refine (card_union_le ..).trans (Nat.add_le_add ?_ card_image_le)
    refine (card_union_le ..).trans (Nat.add_le_add ?_ card_image_le)
    exact (card_union_le ..).trans (Nat.add_le_add (card_le_card (rows_mono h)) card_image_le)
  refine (Nat.cast_le.mpr a).trans ?_
  push_cast
  exact add_le_add (add_le_add (add_le_add_left (pair_count hi hj h) _) (pair_count hi hl h))
    (pair_count hj hl h)

end Trio
end Runner
