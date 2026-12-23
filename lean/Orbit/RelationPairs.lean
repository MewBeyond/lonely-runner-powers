import Orbit.SignedAlphabet

noncomputable section
open Finset
namespace Runner
namespace Trio

variable {i j K N : ℕ} {q : Row₂}

lemma two_iff : q ∈ twoRows K i j ↔
    q ≠ 0 ∧ (q.1 ∈ band K ∧ q.2 ∈ band K) ∧ q.1*i+q.2*j=0 := by
  simp only [twoRows,mem_returns,duoBox,mem_product,pairDir]

lemma right_projection (hi : 0 < i) :
    Set.InjOn Prod.snd (twoRows K i j : Set Row₂) := by
  rintro ⟨a,b⟩ h ⟨c,d⟩ g e
  change b=d at e
  subst d
  have he : a*(i:ℤ)=c*i := add_right_cancel ((two_iff.mp h).2.2.trans (two_iff.mp g).2.2.symm)
  exact Prod.ext (mul_right_cancel₀ (Int.natCast_ne_zero.mpr hi.ne') he) rfl

lemma right_nonzero (hi : 0 < i) (h : q ∈ twoRows K i j) : q.2 ≠ 0 := by
  intro e
  obtain ⟨hu,-,hg⟩ := two_iff.mp h
  rw [e,zero_mul,add_zero] at hg
  exact hu (Prod.ext ((mul_eq_zero.mp hg).resolve_right (Int.natCast_ne_zero.mpr hi.ne')) e)

lemma right_count (hi : 0 < i) (K j : ℕ) :
    ((twoRows K i j).card:ℝ) ≤ 2*K*(1/(red i j:ℝ)) := by
  refine multiple_card Prod.snd (red_pos hi j) (right_projection hi) fun q h => ?_
  obtain ⟨-,⟨-,g⟩,he⟩ := two_iff.mp h
  exact ⟨mem_erase.mpr ⟨right_nonzero hi h,g⟩,two_div hi he⟩

lemma flip_rows (K i j : ℕ) : (twoRows K i j).card ≤ (twoRows K j i).card := by
  apply card_le_card_of_injOn Prod.swap
  · intro q hq
    obtain ⟨h,⟨a,b⟩,e⟩ := two_iff.mp hq
    exact two_iff.mpr ⟨fun g => h (by simpa using congrArg Prod.swap g),⟨b,a⟩,
      (add_comm ..).trans e⟩
  exact Prod.swap_injective.injOn

lemma pair_count (hi : 0 < i) (hj : 0 < j) (h : N ≤ K) :
    ((twoRows N i j).card:ℝ) ≤ 2*K*(1/(high i j:ℝ)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) (by norm_num : (0:ℝ)≤2))
      (by positivity : (0:ℝ) ≤ 1/high i j))
  rw [high]
  rcases max_choice (red i j) (red j i) with e|e
  · rw [e];exact right_count hi N j
  rw [e];exact (Nat.cast_le.mpr (flip_rows N i j)).trans (right_count hj N i)

end Trio
end Runner
