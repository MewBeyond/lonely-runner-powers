import Orbit.SetProgression

noncomputable section
open Finset
namespace Runner
namespace Graphs

variable {m : ℕ} {S : Finset ℤ}

lemma Controlled.many (hs : Controlled S (bp m)) (hm : 38 ≤ m)
    (hk : bp (26*(m:ℝ)) ≤ m+bits (4*S.card)) :
    ∃ (b : ℕ) (d : ℤ), 0 < b ∧
      (length m:ℝ) ≤ bp m^5 * (inAP S (length m) b d).card := by
  obtain ⟨b,hb,he⟩ := hs.generate hm hk
  obtain ⟨d,hd⟩ := progressions hs.1 he
  have h₁ : (S.card:ℝ)*length m ≤ (diffs S 3 2).card*(inAP S (length m) b d).card :=
    by exact_mod_cast hd
  have h₂ : ((diffs S 3 2).card:ℝ) ≤ bp m^5*S.card := hs.growth 3 2
  refine ⟨b,d,hb,?_⟩
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (card_pos.mpr hs.1) : (0:ℝ) < S.card)
  exact (h₁.trans (mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg _))).trans_eq (by ring)

theorem Graph.progression {G : Graph} {f : ℝ}
    (hm : m = 18+6*f) (hb : 38 ≤ m)
    (hk : bp (26*(m:ℝ)) ≤ bits G.places) (he : G.density (bp (-f))) :
    ∃ (b : ℕ) (d : ℤ), 0 < b ∧
      (length m:ℝ) ≤ bp m^5 * (inAP G.S (length m) b d).card := by
  have hp := bp_pos (-f)
  have hm' : bp m * (bp (-f))^6 = 2^18 := by
    rw [bp_pow,← bp_add,show (m:ℝ)+ -f*↑(6:ℕ)=18 by push_cast;linarith]
    norm_num [bp]
  obtain ⟨S,hS,hg,hs⟩ := Graph.extract hp he hm'
  have hn := G.places_pos
  have hq : bp (26*(m:ℝ)) ≤ m+bits (4*S.card) := by
    have h₁ := (div_le_iff₀ (by norm_num : (0:ℝ)<4)).mp hg
    have h₂ : bp (-f + bits G.places) ≤ 4*(S.card:ℝ) := by
      rw [bp_add,bp_bits hn,mul_comm 4];exact h₁
    have hh := (bp_le_iff (by have := card_pos.mpr hs.1;positivity : 0 < 4*(S.card:ℝ))).mp h₂
    linarith only [hh,hk,hm]
  obtain ⟨b,d,hb,hd⟩ := hs.many hb hq
  have h₃ : inAP S (length m) b d ⊆ inAP G.S (length m) b d :=
    fun _ hi => mem_filter.mpr ⟨(mem_filter.mp hi).1,hS (mem_filter.mp hi).2⟩
  exact ⟨b,d,hb,hd.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card h₃))
    (pow_nonneg (bp_nn m) _))⟩

end Graphs
end Runner
