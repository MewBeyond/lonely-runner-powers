import Orbit.LinePacking

noncomputable section
open Finset
namespace Runner
namespace Trio.Plot

variable {N : ℝ} {k A L : ℕ}

lemma packing_price (hN : 1 ≤ N) (hl : N ≤ L) (hm : (L:ℝ) ≤ 2*N)
    (ha : (A:ℝ) ≤ 2*N^3) (hk : L ≤ k) :
    (↑(k^2*A^2*L^2:ℕ):ℝ) + ↑(A^3*k*(4*(k/L)+1):ℕ) ≤
      (k:ℝ)^2*(64*N^8) := by
  have hn : 0 < N := zero_lt_one.trans_le hN
  have he : ((k/L:ℕ):ℝ)*N ≤ k := by
    refine (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (k/L))).trans ?_
    exact_mod_cast Nat.div_mul_le_self k L
  have hx : (4*((k/L:ℕ):ℝ)+1)*N ≤ 5*k := by
    have h : N ≤ (k:ℝ) := hl.trans (Nat.cast_le.mpr hk)
    linarith
  have h0 : (0:ℝ) ≤ 4*((k/L:ℕ):ℝ)+1 := by positivity
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
  have h1 := mul_le_mul (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg A) ha 2) (sq_nonneg (k:ℝ)))
    (pow_le_pow_left₀ (Nat.cast_nonneg L) hm 2) (sq_nonneg (L:ℝ)) (by positivity)
  have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg A) ha 3) (Nat.cast_nonneg (α:=ℝ) k)) h0
  have h3 := mul_le_mul_of_nonneg_left hx (show 0 ≤ (k:ℝ)*N^8 by positivity)
  linarith only [h1,h2,h3,show 0 ≤ (k:ℝ)^2*N^8 by positivity]

lemma alphabet_price {S : Finset ℕ} {B : Finset ℤ} {I : Finset Cell}
    (hp : I ⊆ project S) (h : ∀ u ∈ I, ∃ q, Valid B u q)
    (hN : 1 ≤ N) (ha : (B.card:ℝ) ≤ 2*N^3) :
    (I.card:ℝ) ≤ (S.card:ℝ)^2*(64*N^8) := by
  let L := ⌈N⌉₊
  have hl : 0 < L := Nat.ceil_pos.mpr (zero_lt_one.trans_le hN)
  have hm : (L:ℝ) ≤ 2*N := by
    linarith only [Nat.ceil_lt_add_one (show 0 ≤ N by linarith),hN]
  rcases le_or_gt L S.card with hk|hk
  · exact (packing hp hl h).trans (packing_price hN (Nat.le_ceil N) hm ha hk)
  have hk' : (S.card:ℝ) ≤ 64*N^8 := by
    have h8 : N ≤ N^8 := le_self_pow₀ hN (by decide)
    linarith only [hm,h8,hN,Nat.cast_lt (α:=ℝ) |>.mpr hk]
  have h₁ := Nat.cast_le (α:=ℝ) |>.mpr (card_le_card hp)
  rw [project,card_product,card_product,Nat.cast_mul,Nat.cast_mul] at h₁
  exact h₁.trans ((show (S.card:ℝ)*(S.card*S.card)=(S.card:ℝ)^2*S.card by ring).trans_le
    (mul_le_mul_of_nonneg_left hk' (sq_nonneg _)))

end Trio.Plot
end Runner
