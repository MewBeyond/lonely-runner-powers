import Orbit.ShortBohr
import Orbit.LogValues

noncomputable section
open Finset
namespace Runner
namespace Graphs

def lengthIndex (m : ℕ) := 240+24*m
def length (m : ℕ) : ℕ := 2^lengthIndex m

variable {n m : ℕ}

lemma plus_budget (hm : 38 ≤ m) :
    (m:ℝ)+((lengthIndex m:ℝ)+2)*(16384 * bp m ^24) < bp (26*(m:ℝ)) := by
  have ht : (38:ℝ) ≤ m := by exact_mod_cast hm
  have hs : (m:ℝ) ≤ bp m := by
    rw [bp_nat];exact_mod_cast Nat.lt_two_pow_self.le
  have hz : (lengthIndex m:ℝ)+2 ≤ 32*bp m := by
    rw [lengthIndex];push_cast;linarith only [hs,ht]
  have h₁ : (m:ℝ) ≤ bp (19+25*(m:ℝ)) := hs.trans (bp_mono (by linarith))
  have h₂ : ((lengthIndex m:ℝ)+2)*(16384 * bp m ^24) ≤ bp (19+25*(m:ℝ)) := by
    refine le_trans (mul_le_mul_of_nonneg_right hz
      (by have := bp_pos m;positivity : (0:ℝ) ≤ 16384 * bp m ^24)) ?_
    rw [show (32:ℝ)=bp 5 by norm_num [bp],
      show (16384:ℝ)=bp 14 by norm_num [bp],bp_pow,
      ← bp_add,← bp_add,← bp_add,bp_le]
    push_cast;linarith
  refine lt_of_le_of_lt (add_le_add h₁ h₂) ?_
  rw [← two_mul,← bp_one,← bp_add,bp_lt]
  linarith

lemma spectrum_cap [NeZero n] {B : Finset (ZMod n)}
    (hb : B.Nonempty) (h : (n:ℝ) ≤ 24*bp m ^12*B.card) :
    ((large B).card:ℝ) ≤ 16384*bp m ^24 := by
  have h₁ := pow_le_pow_left₀ (Nat.cast_nonneg n) h 2
  have h₂ := large_size hb
  apply le_of_mul_le_mul_right _ (pow_pos (Nat.cast_pos.mpr (card_pos.mpr hb) : (0:ℝ)<B.card) 2)
  linarith only [h₁,h₂,mul_nonneg (pow_nonneg (bp_nn m) 24) (sq_nonneg (B.card:ℝ))]

lemma bohr_budget [NeZero n] {B : Finset (ZMod n)} (hm : 38 ≤ m) (hb : B.Nonempty)
    (h : (n:ℝ) ≤ 24*bp m ^12*B.card)
    (hk : bp (26*(m:ℝ)) ≤ m + bits n) :
    (4*length m)^(large B).card < n := by
  have hg := spectrum_cap hb h
  have h₁ := mul_le_mul_of_nonneg_left hg
    (show 0 ≤ (lengthIndex m:ℝ)+2 by positivity)
  have h₂ : ((lengthIndex m:ℝ)+2)*(large B).card < bits n := by
    linarith only [h₁,hk,plus_budget hm]
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  rw [← Nat.cast_lt (α:=ℝ),Nat.cast_pow,Nat.cast_mul,length,bp_cast]
  have h₃ : (↑(4:ℕ):ℝ)*bp (lengthIndex m) = bp ((lengthIndex m:ℝ)+2) := by
    rw [bp_add,show bp 2 = 4 by norm_num [bp]]
    push_cast;ring
  rw [h₃,bp_pow]
  exact (bp_strict h₂).trans_eq (bp_bits hn)

end Graphs
end Runner
