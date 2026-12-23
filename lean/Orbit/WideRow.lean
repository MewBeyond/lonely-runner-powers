import Orbit.Boxes

noncomputable section
open Finset
namespace Runner

lemma inv_sqrt_step (i : ℕ) :
    (Real.sqrt ((i+1:ℕ):ℝ))⁻¹ ≤
      2 * (Real.sqrt ((i+1:ℕ):ℝ) - Real.sqrt i) := by
  push_cast
  have hi : (0:ℝ) ≤ i := by positivity
  have hp := Real.sqrt_pos.mpr (show 0 < (i:ℝ)+1 by positivity)
  rw [← one_div,div_le_iff₀ hp]
  linarith only [sq_nonneg (Real.sqrt ((i:ℝ)+1) - Real.sqrt i),
    Real.sq_sqrt hi,Real.sq_sqrt (show 0 ≤ (i:ℝ)+1 by positivity)]

def wei (i : ℕ) := (Real.sqrt (i:ℝ))⁻¹
lemma wei_nn (i : ℕ) : 0 ≤ wei i := by unfold wei; positivity
lemma wei_pos {i : ℕ} (hi : 0 < i) : 0 < wei i := by unfold wei; positivity

lemma sum_wei (A : ℝ) (h : 0 ≤ A) :
    ∑ i ∈ Icc 1 ⌊A⌋₊, wei i ≤ 2*Real.sqrt A := by
  let a := ⌊A⌋₊
  have e : Icc 1 a = (range a).image (· + 1) := by
    ext i
    rw [mem_Icc,mem_image]
    simp only [mem_range]
    exact ⟨fun h => ⟨i-1,by omega,by omega⟩, by rintro ⟨j,hj,rfl⟩; omega⟩
  change ∑ i ∈ Icc 1 a, wei i ≤ _
  rw [e,sum_image (by intro i _ j _ h; dsimp at h; omega : Set.InjOn (·+1) ↑(range a))]
  refine le_trans (sum_le_sum (s:=range a) fun i _ => inv_sqrt_step i) ?_
  rw [← mul_sum,sum_range_sub (fun i => Real.sqrt (i:ℝ)),Nat.cast_zero,Real.sqrt_zero,sub_zero]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Nat.floor_le h)) (by norm_num)

def pressure (f i : ℕ) := wei (red f i) * wei (red i f)

lemma pressure_pos {i f : ℕ} (hi : 0 < i) (hf : 0 < f) :
    0 < pressure f i := mul_pos (wei_pos (red_pos hf _)) (wei_pos (red_pos hi _))

variable {e A D : ℝ} {R : Links} {S T : Finset ℕ} {i j f g : ℕ}

lemma rect.short_neighbor (H : rect e A D R f g) (hi : 0 < i) (hf : 0 < f)
    (hg : 0 < g) (hj : 0 < j) (he : j ∈ hood R i) :
    (red g j,red j g) ∈ Icc 1 ⌊A/co i f⌋₊ ×ˢ Icc 1 ⌊D/co f i⌋₊ := by
  obtain ⟨a,b⟩ := mem_product.mp (H.neighbor hi hf he)
  exact mem_product.mpr ⟨mem_Icc.mpr ⟨red_pos hg _,(mem_Icc.mp a).2⟩,
    mem_Icc.mpr ⟨red_pos hj _,(mem_Icc.mp b).2⟩⟩

lemma rect.wide_row (H : rect e A D R f g) (hi : 0 < i) (hf : 0 < f) (hg : 0 < g)
    (hR : R ⊆ S ×ˢ T) (ht : PosSet T) (ha : 0 ≤ A) (hd : 0 ≤ D) :
    ∑ j ∈ hood R i, pressure g j / pressure f i ≤ 4 * Real.sqrt (A*D) := by
  let X := A/co i f
  let Y := D/co f i
  have i0 := co_pos hi f
  have f0 := co_pos hf i
  have hx : 0 ≤ X := div_nonneg ha i0.le
  have hy : 0 ≤ Y := div_nonneg hd f0.le
  let W := fun e : ℕ × ℕ => wei e.1 * wei e.2
  have hsub : (hood R i).image (fun j => (red g j,red j g)) ⊆
      Icc 1 ⌊X⌋₊ ×ˢ Icc 1 ⌊Y⌋₊ := by
    intro a h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    exact H.short_neighbor hi hf hg (ht j (hood_sub hR i hj)) hj
  have b := sum_le_sum_of_subset_of_nonneg hsub
    (f:=W) (fun _ _ _ => mul_nonneg (wei_nn _) (wei_nn _))
  rw [sum_image (pair_inj hg).injOn,sum_product] at b
  dsimp only [W] at b
  simp only [← mul_sum, ← sum_mul] at b
  rw [← sum_div,div_le_iff₀ (pressure_pos hi hf)]
  refine (b.trans (mul_le_mul (sum_wei X hx) (sum_wei Y hy)
    (sum_nonneg (fun j _ => wei_nn j)) (by positivity))).trans_eq ?_
  unfold X Y pressure wei co
  rw [Real.sqrt_div ha,Real.sqrt_div hd, Real.sqrt_mul ha]
  ring

end Runner
