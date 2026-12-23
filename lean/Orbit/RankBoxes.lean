import Orbit.Compression

/-! Fix one speed and count neighbors by compressed reduced ratios.
Their two positive coordinates recover the other speed. -/

noncomputable section
open Finset
namespace Runner
namespace Trio

def room (S : Finset ℕ) (v : ℕ) (Y : ℝ) := S.filter (fun w => (high v w:ℝ) ≤ Y)
def remote (S : Finset ℕ) (v : ℕ) (Y : ℝ) := S.filter (fun w => Y < (high v w:ℝ))
def token (S : Finset ℕ) (v w : ℕ) :=
  (red (code S v) (code S w),red (code S w) (code S v))

variable {S I : Finset ℕ} {v w n h : ℕ} {X Y U : ℝ}
lemma token_inj (hs : PosSet S) (hi : I ⊆ S) (v : ℕ) :
    Set.InjOn (token S v) ↑I := by
  intro i h1 j h2 e
  obtain ⟨a,b⟩ := Prod.mk.inj e
  exact code_inj hs (hi h1) (hi h2) (red_inj (code_pos ..) b a)

lemma square_count (hs : PosSet S) (hi : I ⊆ S)
    (hm : ∀ i ∈ I, rankHeight S v i ≤ n) : I.card ≤ n^2 := by
  have h1 : I.image (token S v) ⊆ Icc 1 n ×ˢ Icc 1 n := by
    intro t ht
    obtain ⟨i,hg,rfl⟩ := mem_image.mp ht
    obtain ⟨a,b⟩ := max_le_iff.mp (hm i hg)
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨red_pos (code_pos ..) _,a⟩,
      mem_Icc.mpr ⟨red_pos (code_pos ..) _,b⟩⟩
  have g := card_le_card h1
  rw [card_image_of_injOn (token_inj hs hi _),card_product,Nat.card_Icc] at g
  simpa only [Nat.add_sub_cancel,pow_two] using g

lemma edge_count (hs : PosSet S) (hi : I ⊆ S)
    (hm : ∀ i ∈ I, rankHeight S v i = n) : I.card ≤ 2*n := by
  have h1 : I.image (token S v) ⊆ ({n} ×ˢ Icc 1 n) ∪ (Icc 1 n ×ˢ {n}) := by
    intro t ht
    obtain ⟨i,hg,rfl⟩ := mem_image.mp ht
    have h : max (token S v i).1 (token S v i).2 = n := hm i hg
    rcases le_total (token S v i).1 (token S v i).2 with e|e
    · rw [max_eq_right e] at h
      exact mem_union_right _ (mem_product.mpr
        ⟨mem_Icc.mpr ⟨red_pos (code_pos ..) _,e.trans_eq h⟩,mem_singleton.mpr h⟩)
    rw [max_eq_left e] at h
    exact mem_union_left _ (mem_product.mpr
      ⟨mem_singleton.mpr h,mem_Icc.mpr ⟨red_pos (code_pos ..) _,e.trans_eq h⟩⟩)
  have g := (card_le_card h1).trans (card_union_le ..)
  rw [card_image_of_injOn (token_inj hs hi _)] at g
  simpa [two_mul] using g

lemma room_count (H : ValGap h S) (hs : PosSet S) (hv : v ∈ S)
    (hh : h ≠ 0) (hu : 0 ≤ U) (hy : Y ≤ U^h) :
    ((room S v Y).card:ℝ) ≤ U^2 := by
  have h1 (i : ℕ) (g : i ∈ room S v Y) : rankHeight S v i ≤ ⌊U⌋₊ := by
    obtain ⟨hi,hg⟩ := mem_filter.mp g
    apply Nat.le_floor
    apply le_of_pow_le_pow_left₀ hh hu
    exact le_trans (by exact_mod_cast H.high_code hs hv hi :
      (rankHeight S v i:ℝ)^h ≤ high v i) (hg.trans hy)
  have h2 := square_count hs (filter_subset _ _) h1
  exact (by exact_mod_cast h2 : ((room S v Y).card:ℝ) ≤ (⌊U⌋₊:ℝ)^2).trans
    (pow_le_pow_left₀ (by positivity) (Nat.floor_le hu) 2)

end Trio
end Runner
