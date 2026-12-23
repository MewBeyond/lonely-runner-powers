import Orbit.RowSpacing

noncomputable section
open Finset
namespace Runner
namespace Trio
variable {u : Cell} {r q : Row} {L K M : ℕ}

lemma lattice_scalars (h : 0<L) (g : L ≤ K) (e : 0<M) (b : M ≤ 2*L*K) :
    (↑((2*(2*L*K/M)+1)*(2*K/L+1)):ℝ) ≤ 18*(K:ℝ)^2 / M := by
  have h1 : ((2*L*K/M:ℕ):ℝ) * M ≤ 2*(L:ℝ)*K := by exact_mod_cast Nat.div_mul_le_self ..
  have h2 : ((2*K/L:ℕ):ℝ)*L ≤ 2*(K:ℝ) := by exact_mod_cast Nat.div_mul_le_self ..
  have hg : (L:ℝ) ≤ K := by exact_mod_cast g
  have hb : (M:ℝ) ≤ 2*(L:ℝ)*K := by exact_mod_cast b
  have hl : 0 < (L:ℝ) := by positivity
  push_cast
  rw [le_div_iff₀ (by positivity),mul_right_comm]
  refine le_trans (b:=(6*L*K:ℝ)*(3*K/L:ℝ)) ?_ ?_
  · exact mul_le_mul (by linarith only [h1,hb]) (by
      rw [le_div_iff₀ hl];linarith only [h2,hg]) (by positivity) (by positivity)
  exact le_of_eq (by field_simp;ring)

lemma Positive.span_pos (hu : Positive u) : 0 < span₃ u := by
  rw [hu.span];exact (hu.lower .x).trans_le (coord_top ..)

lemma lattice_count (hu : Positive u) (hr : r ∈ allOn u K)
    (hm : ∀ q ∈ allOn u K, length₃ r ≤ length₃ q) (hh : span₃ u ≤ 2*length₃ r*K) :
    ((allOn u K).card:ℝ) ≤ 18*(K:ℝ)^2 / span₃ u := by
  obtain ⟨hr0,hl,he⟩ := mem_allOn.mp hr
  have hp := length_pos hr0
  let L := length₃ r
  choose! t ht using fun q (h : q ∈ allOn u K) => cross_multiple hu he (mem_allOn.mp h).2.2
  obtain ⟨a,ha⟩ := length_attained r
  let f := fun q => (t q,slotIndex K L (at₃ q a))
  have hin : Set.InjOn f ↑(allOn u K) := by
    intro q hq s hs e
    have eg : t q=t s := congrArg Prod.fst e
    exact slot_identifies hr hq hs hm ha (by rw [ht _ hq,ht _ hs,eg]) (congrArg Prod.snd e)
  have hc : (allOn u K).card ≤ ((band (2*L*K/span₃ u)) ×ˢ range (2*K/L+1)).card := by
    refine card_le_card_of_injOn f ?_ hin
    intro q hq
    have hg := (mem_allOn.mp hq).2.1
    refine mem_product.mpr ⟨band_nat.mpr ?_,slotIndex_bound ((coord_length q a).trans hg)⟩
    exact (Nat.le_div_iff_mul_le hu.span_pos).mpr (annular_cap hu le_rfl hg (ht q hq))
  rw [card_product,band_card,card_range] at hc
  exact (Nat.cast_le.mpr hc).trans (lattice_scalars hp hl hu.span_pos hh)

lemma transverse (hu : Positive u) (hr : r ∈ allOn u K) (hq : q ∈ allOn u K)
    (he : ¬ Parallel r q) : span₃ u ≤ 2*length₃ r*K := by
  obtain ⟨t,ht⟩ := cross_multiple hu (mem_allOn.mp hr).2.2 (mem_allOn.mp hq).2.2
  have hp : t ≠ 0 := by
    rintro rfl
    apply he
    rw [← cross_zero,ht];simp [mul₃]
  exact (Nat.le_mul_of_pos_left (span₃ u) (Int.natAbs_pos.mpr hp)).trans
    (annular_cap hu le_rfl (mem_allOn.mp hq).2.1 ht)

end Trio
end Runner
