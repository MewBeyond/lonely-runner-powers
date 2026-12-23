import Orbit.HarmonicCount

noncomputable section
open Finset
namespace Runner
namespace Trio

def alphabet (K : ℕ) := (band K).erase 0

variable {m K i j : ℕ} {n a b : ℤ}

lemma band_nat : n ∈ band K ↔ n.natAbs ≤ K := by
  rw [band_iff,Int.abs_eq_natAbs,Int.ofNat_le]
lemma alphabet_iff : n ∈ alphabet K ↔ n ≠ 0 ∧ n.natAbs ≤ K := by
  rw [alphabet,mem_erase,band_nat]

lemma band_card (K : ℕ) : (band K).card = 2*K+1 := by
  rw [band,Int.card_Icc]
  omega

lemma alphabet_card (K : ℕ) : (alphabet K).card = 2*K := by
  rw [alphabet,card_erase_of_mem (zero_mem_band _),band_card]
  omega

lemma signed_slot (hn : n ∈ alphabet K) (hm : (m:ℤ) ∣ n) (hp : 0 < m) :
    ∃ a ∈ alphabet (K/m), n = (m:ℤ)*a := by
  obtain ⟨ha,hb⟩ := alphabet_iff.mp hn
  obtain ⟨a,rfl⟩ := hm
  rw [Int.natAbs_mul,Int.natAbs_natCast] at hb
  exact ⟨a,alphabet_iff.mpr ⟨right_ne_zero_of_mul ha,
    (Nat.le_div_iff_mul_le hp).mpr (by rw [mul_comm];exact hb)⟩,rfl⟩

lemma multiple_card {α : Type*} {I : Finset α} (f : α → ℤ) (hp : 0 < m)
    (hf : Set.InjOn f ↑I) (h : ∀ q ∈ I, f q ∈ alphabet K ∧ (m:ℤ) ∣ f q) :
    (I.card:ℝ) ≤ (2*K:ℝ)*(1/m:ℝ) := by
  classical
  have he : I.image f ⊆ (alphabet (K/m)).image (fun a => (m:ℤ)*a) := by
    refine image_subset_iff.mpr fun q hq => ?_
    obtain ⟨a,g,e⟩ := signed_slot (h q hq).1 (h q hq).2 hp
    exact mem_image.mpr ⟨a,g,e.symm⟩
  have hc := (card_le_card he).trans card_image_le
  rw [card_image_of_injOn hf,alphabet_card] at hc
  rw [← div_eq_mul_one_div,le_div_iff₀ (Nat.cast_pos.mpr hp)]
  exact_mod_cast (Nat.mul_le_mul_right m hc).trans
    (by rw [mul_assoc];exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self ..))

lemma two_value (hi : 0 < i) (h : a*i+b*j=0) :
    a*red i j+b*red j i=0 := by
  apply mul_right_cancel₀ (Int.natCast_ne_zero.mpr (Nat.gcd_pos_of_pos_left j hi).ne')
  rw [zero_mul,add_mul,mul_assoc,mul_assoc,← Int.natCast_mul,← Int.natCast_mul,red_mul,
    Nat.gcd_comm,red_mul]
  exact h

lemma two_div (hi : 0 < i) (h : a*i+b*j=0) : (red i j:ℤ) ∣ b := by
  apply (red_cop hi j).isCoprime.dvd_of_dvd_mul_right
  exact ⟨-a,by linear_combination two_value hi h⟩

end Trio
end Runner
