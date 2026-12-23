import Orbit.EdgeNorm

noncomputable section
open Finset
namespace Runner

def band (e A : ℝ) := Icc ⌈(1-e)*A⌉₊ ⌊A⌋₊
def rect (e : ℝ) (A D : ℝ) (R : Links) (f g : ℕ) :=
  ∀ i j, (i,j) ∈ R →
    (1-e)*A ≤ co i f * co g j ∧ co i f * co g j ≤ A ∧
    (1-e)*D ≤ co f i * co j g ∧ co f i * co j g ≤ D

variable {e A D : ℝ} {R : Links} {S T : Finset ℕ} {i j f g : ℕ}

lemma band_mem {n : ℕ} (h : (1-e)*A ≤ n) (h' : (n:ℝ) ≤ A) :
    n ∈ band e A := mem_Icc.mpr ⟨Nat.ceil_le.mpr h,Nat.le_floor h'⟩

lemma band_card (he : 0 ≤ e) (hA : 0 ≤ A) :
    ((band e A).card:ℝ) ≤ 1+e*A := by
  unfold band
  rw [Nat.card_Icc]
  by_cases h : ⌈(1-e)*A⌉₊ ≤ ⌊A⌋₊+1
  · rw [Nat.cast_sub h,Nat.cast_add,Nat.cast_one]
    linarith only [Nat.floor_le hA,Nat.le_ceil ((1-e)*A)]
  rw [Nat.sub_eq_zero_of_le (le_of_not_ge h), Nat.cast_zero]
  positivity

lemma rect.flip (H : rect e A D R f g) : rect e D A (rev R) g f := by
  intro i j h
  obtain ⟨a,b,c,d⟩ := H _ _ (mem_rev.mp h)
  rw [mul_comm (co i g),mul_comm (co g i)]
  exact ⟨c,d,a,b⟩

lemma rect.neighbor (H : rect e A D R f g) (hi : 0 < i) (hf : 0 < f)
    (hj : j ∈ hood R i) :
    (red g j, red j g) ∈ band e (A/co i f) ×ˢ band e (D/co f i) := by
  obtain ⟨a,b,c,d⟩ := H _ _ (mem_hood.mp hj)
  have i0 := co_pos hi f
  have f0 := co_pos hf i
  apply mem_product.mpr
  constructor
  · refine band_mem ?_ ?_
    · rw [← mul_div_assoc,div_le_iff₀ i0, mul_comm _ (co i f)]
      exact a
    · rw [le_div_iff₀ i0,mul_comm]
      exact b
  refine band_mem ?_ ?_
  · rw [← mul_div_assoc,div_le_iff₀ f0,mul_comm _ (co f i)]
    exact c
  rw [le_div_iff₀ f0,mul_comm]
  exact d

lemma pair_inj (hg : 0 < g) :
    Function.Injective (fun j => (red g j,red j g)) :=
  fun _ _ h => red_inj hg (congrArg Prod.snd h) (congrArg Prod.fst h)

lemma rect.degree_le (H : rect e A D R f g) (hi : 0 < i) (hf : 0 < f) (hg : 0 < g)
    (he : 0 ≤ e) (ha : 0 ≤ A) (hd : 0 ≤ D) :
    degree R i ≤ (1+e*A/co i f)*(1+e*D/co f i) := by
  have h := card_le_card_of_injOn (s:=hood R i) (t:=band e (A/co i f) ×ˢ band e (D/co f i))
    (fun j => (red g j,red j g)) (fun _ h => H.neighbor hi hf h) (pair_inj hg).injOn
  rw [card_product] at h
  unfold degree
  have h1 := Nat.cast_le (α:=ℝ) |>.mpr h
  rw [Nat.cast_mul] at h1
  rw [mul_div_assoc,mul_div_assoc]
  have hi' := co_pos hi f
  have hf' := co_pos hf i
  exact h1.trans (mul_le_mul (band_card he (by positivity))
    (band_card he (by positivity)) (by positivity) (by positivity))

end Runner
