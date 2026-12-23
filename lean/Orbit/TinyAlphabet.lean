import Orbit.SectorLimit

noncomputable section
open Finset
namespace Runner
namespace Sectors
open Trio

def smallBox (j : ℕ) := (alphabet (2^j)).filter fun a =>
  (res 3 a.natAbs:ℝ) ≤ bp (j/32)

def symbol (a : ℤ) := (decide (0 < a),cubePart a.natAbs,res 3 a.natAbs)
def stencil (j : ℕ) :=
  (univ : Finset Bool) ×ˢ Icc 1 ⌊bp (j/3)⌋₊ ×ˢ Icc 1 ⌊bp (j/32)⌋₊

variable {j : ℕ} {a b : ℤ}

lemma symbol_mem (ha : a ∈ smallBox j) : symbol a ∈ stencil j := by
  obtain ⟨h,e⟩ := mem_filter.mp ha
  obtain ⟨hz,hl⟩ := alphabet_iff.mp h
  have hv := Int.natAbs_pos.mpr hz
  refine mem_product.mpr ⟨mem_univ _,mem_product.mpr
    ⟨mem_Icc.mpr ⟨cubePart_pos _,Nat.le_floor ?_⟩,mem_Icc.mpr ⟨res_pos _ _,Nat.le_floor e⟩⟩⟩
  have hh : cubePart a.natAbs^3 ≤ 2^j :=
    (Nat.le_of_dvd hv ⟨_,(res_three hv).symm⟩).trans hl
  apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (bp_nn _)
  rw [bp_pow,show (j:ℝ)/3*↑(3:ℕ)=j by push_cast;ring,← bp_cast]
  exact_mod_cast hh

lemma symbol_inj (j : ℕ) : Set.InjOn symbol ↑(smallBox j) := by
  intro a ha b hb e
  have g := Int.natAbs_pos.mpr (alphabet_iff.mp (mem_filter.mp ha).1).1
  have h := Int.natAbs_pos.mpr (alphabet_iff.mp (mem_filter.mp hb).1).1
  simp only [symbol,Prod.mk.injEq,decide_eq_decide] at e
  have eqn := res_three g
  rw [e.2.1,e.2.2,res_three h] at eqn
  omega

lemma small_card (j : ℕ) : ((smallBox j).card:ℝ) ≤ 2*bp (35*j/288)^3 := by
  have hh := card_le_card_of_injOn symbol (t:=stencil j)
    (s:=smallBox j) (fun _ => symbol_mem) (symbol_inj j)
  rw [stencil,card_product,card_product,Nat.card_Icc,Nat.card_Icc,
    Nat.add_sub_cancel,Nat.add_sub_cancel,card_univ,Fintype.card_bool] at hh
  refine (Nat.cast_le.mpr hh).trans ?_
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num : (0:ℝ) ≤ 2)
  refine (mul_le_mul (Nat.floor_le (bp_nn _)) (Nat.floor_le (bp_nn _))
    (Nat.cast_nonneg _) (bp_nn _)).trans_eq ?_
  rw [← bp_add,bp_pow];push_cast;congr 1;ring

end Sectors
end Runner
