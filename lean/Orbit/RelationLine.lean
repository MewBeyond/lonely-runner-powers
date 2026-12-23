import Orbit.BoxLattice

noncomputable section
open Finset
namespace Runner
namespace Trio
variable {u : Cell} {r q s : Row} {K : ℕ}

lemma Parallel.trans (h : Parallel r q) (g : Parallel r s) (hr : r ≠ 0) : Parallel q s := by
  obtain ⟨a,e⟩ := length_attained r
  have he := length_pos hr
  rw [← e] at he
  have ha := Int.natAbs_pos.mp he
  intro i j
  apply mul_left_cancel₀ ha
  rw [← mul_assoc,← mul_assoc,h a i,h a j]
  linear_combination at₃ q a * g i j

lemma Parallel.factor {t : ℤ} (h : Parallel (mul₃ t q) s) (ht : t ≠ 0) : Parallel q s := by
  intro i j
  have e := h i j
  rw [at_mul,at_mul,mul_assoc,mul_assoc] at e
  exact mul_left_cancel₀ ht e

lemma mul_full {n : ℤ} (h : full (mul₃ n q)) : full q := by
  apply full_iff.mpr
  intro a
  have e := full_iff.mp h a
  rw [at_mul] at e
  exact right_ne_zero_of_mul e

def Pure (u : Cell) (K : ℕ) (p : Row) :=
  p ∈ listed u K ∧ content p = 1 ∧ ∀ q ∈ listed u K, ∃ t, q = mul₃ t p

lemma pure_of_line (hr : r ≠ 0) (h : ∀ q ∈ listed u K, Parallel r q) (hq : q ∈ listed u K) :
    ∃ p, Pure u K p := by
  have g := (mem_allOn.mp (listed_sub u K hq)).1
  obtain ⟨p,hp,ep⟩ := reduce_row g
  have hc := content_pos g
  have ht : (content q:ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hc.ne'
  refine ⟨p,?_,hp,?_⟩
  · obtain ⟨hl,hh,he⟩ := mem_listed.mp hq
    rw [ep,mul₃_length,Int.natAbs_natCast] at hl
    rw [ep] at hh
    rw [ep,dot_mul] at he
    exact mem_listed.mpr ⟨(Nat.le_mul_of_pos_left _ hc).trans hl,mul_full hh,
      (mul_eq_zero.mp he).resolve_left ht⟩
  intro s hs
  have he := (h q hq).trans (h s hs) hr
  rw [ep] at he
  exact (he.factor ht).multiple hp

lemma Pure.count (hp : Pure u K r) :
    ((listed u K).card:ℝ) ≤ 2*K*(1/(length₃ r:ℝ)) := by
  have h1 := length_pos (full_ne (mem_listed.mp hp.1).2.1)
  choose! t ht using hp.2.2
  have g (q) (hq : q ∈ listed u K) : t q ∈ alphabet (K/length₃ r) := by
    have h := mem_listed.mp hq
    rw [alphabet_iff,Nat.le_div_iff_mul_le h1,← mul₃_length,← ht _ hq]
    refine ⟨?_,h.1⟩
    intro e
    apply full_ne h.2.1
    rw [ht _ hq,e];simp [mul₃]
  have hin : Set.InjOn t ↑(listed u K) := fun q hq s hs e => by rw [ht _ hq,ht s hs,e]
  have he := card_le_card_of_injOn t g hin
  rw [alphabet_card] at he
  rw [← div_eq_mul_one_div,le_div_iff₀ (Nat.cast_pos.mpr h1)]
  exact_mod_cast (Nat.mul_le_mul_right _ he).trans
    (by rw [mul_assoc];exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self ..))

/-- A full relation either lies on one primitive line or has a determinant bound. -/
theorem row_count_cases (hu : Positive u) (K : ℕ) :
    ((listed u K).card:ℝ) ≤ 18*(K:ℝ)^2/span₃ u ∨ ∃ p, Pure u K p := by
  by_cases he : (listed u K).Nonempty
  · obtain ⟨q,hq⟩ := he
    obtain ⟨r,hr,hm⟩ := exists_min_image _ length₃
      (show (allOn u K).Nonempty from ⟨q,listed_sub u K hq⟩)
    by_cases h : ∀ s ∈ listed u K, Parallel r s
    · exact .inr (pure_of_line (mem_allOn.mp hr).1 h hq)
    push Not at h
    obtain ⟨s,hs,h⟩ := h
    exact .inl ((Nat.cast_le.mpr (card_le_card (listed_sub u K))).trans
      (lattice_count hu hr hm (transverse hu hr (listed_sub u K hs) h)))
  left
  rw [not_nonempty_iff_eq_empty.mp he,card_empty,Nat.cast_zero]
  positivity

end Trio
end Runner
