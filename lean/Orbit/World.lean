import Orbit.LogValues
import Orbit.RankTail
import Orbit.MomentTest

/-! Package one application of the two-time argument. The common multiple
clears small ratios. B and the frequency budget depend on the gap. -/

noncomputable section
open Finset
namespace Runner
namespace Trio

/-- The common frequency budget and the intermediate height threshold. -/
def freqLimit (κ k : ℕ) := 2^κ * k
def middleHeight (k : ℕ) := bp (bits k/10)

structure World where
  S : Finset ℕ
  c : ℕ → ℝ
  k : ℕ
  B : ℕ
  κ : ℕ
  L : ℕ
  speeds : PosSet S
  size : S.card = k
  many : 500000 ≤ bits k
  budget : 180*(κ:ℝ) ≤ bits k
  Bpos : 0 < B
  Bcap : (B:ℝ) ≤ bp 60
  Lpos : 0 < L
  Lcap : (2:ℝ)^60 * (B:ℝ)^6 * L ≤ bp κ
  clear : ∀ v ∈ S, ∀ w ∈ S, high v w ≤ B → red v w ∣ L
  gap : ValGap 3 S
  nearTail : ∀ v ∈ S, 2*level*(∑ i ∈ remote S v B, 1/(high v i:ℝ)) ≤ collision

namespace World
variable (A : World)

def t := bits A.k
def R := middleHeight A.k
def K := freqLimit A.κ A.k
def N := 2^60*A.B^6*A.L*A.k

lemma kp : 0 < A.k := by
  by_contra! h
  have ht := A.many
  have : A.k=0 := by omega
  rw [this] at ht
  norm_num [bits] at ht

lemma kpos : (0:ℝ) < A.k := Nat.cast_pos.mpr A.kp
lemma k_nonneg : (0:ℝ) ≤ A.k := A.kpos.le
lemma B1 : (1:ℝ) ≤ A.B := by exact_mod_cast A.Bpos
lemma B_pos : (0:ℝ) < A.B := Nat.cast_pos.mpr A.Bpos
lemma L1 : (1:ℝ) ≤ A.L := by exact_mod_cast A.Lpos
lemma L_pos : (0:ℝ) < A.L := Nat.cast_pos.mpr A.Lpos
lemma Rbp : A.R = bp (A.t/10) := rfl
lemma tb : 500000 ≤ A.t := A.many
lemma tκ : 180*(A.κ:ℝ) ≤ A.t := A.budget
lemma kbp : (A.k:ℝ) = bp A.t := (bp_bits A.kpos).symm
lemma Kbp : (A.K:ℝ) = bp (A.κ+A.t) := by
  rw [bp_add,K,freqLimit,Nat.cast_mul,bp_cast,A.kbp]
lemma Nval : (A.N:ℝ) = 2^60*(A.B:ℝ)^6*A.L*A.k := by norm_num [N]

lemma Lb : (A.L:ℝ) ≤ bp A.κ := by
  refine le_trans ?_ A.Lcap
  apply le_mul_of_one_le_left A.L_pos.le
  exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ A.B1)

lemma Np : 0 < A.N := by
  have := A.kp
  have := A.Lpos
  have := A.Bpos
  unfold N
  positivity

lemma Nk : A.N ≤ A.K := by
  apply Nat.cast_le (α:=ℝ) |>.mp
  rw [A.Nval,A.Kbp,bp_add,← A.kbp]
  exact mul_le_mul_of_nonneg_right A.Lcap A.k_nonneg

lemma Rp : 0 < A.R := bp_pos _
lemma R1 : 1 ≤ A.R := one_le_bp (by linarith only [A.tb] : 0 ≤ A.t/10)
lemma big : 10^30 < (A.k:ℝ) := A.kbp ▸ bp_lower_const A.tb

lemma BR : (A.B:ℝ)^2 < A.R := by
  refine lt_of_le_of_lt (pow_le_pow_left₀ A.B_pos.le A.Bcap 2) ?_
  rw [bp_pow,A.Rbp,bp_lt]
  push_cast
  linarith only [A.tb]

lemma BR' : (A.B:ℝ) < A.R := (le_self_pow₀ A.B1 (by decide : 2 ≠ 0)).trans_lt A.BR

lemma Rk : 2*level*A.R < A.k := by
  rw [A.kbp,A.Rbp]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (by norm_num [level,bp] : 2*level ≤ bp 3) (bp_nn _)) ?_
  rw [← bp_add,bp_lt]
  linarith only [A.tb]

lemma Rk' : A.R < A.k := (le_mul_of_one_le_left A.Rp.le
  (show 1 ≤ 2*level by norm_num [level])).trans_lt A.Rk

lemma neighborhood {v : ℕ} (hv : v ∈ A.S) : ((room A.S v A.B).card:ℝ) ≤ (A.B:ℝ)^2 :=
  room_count A.gap A.speeds hv (by decide) A.B_pos.le (le_self_pow₀ A.B1 (by decide))

lemma to_radius {v : ℕ} (hv : v ∈ A.S) :
    ((room A.S v A.R).card:ℝ) ≤ bp (A.t/15) := by
  rw [show A.t/15 = A.t/30*(↑(2:ℕ):ℝ) by push_cast;ring,← bp_pow]
  exact room_count A.gap A.speeds hv (by decide) (bp_nn _) (by
    rw [bp_pow,A.Rbp,bp_le];push_cast;exact le_of_eq (by ring))

lemma to_size {v : ℕ} (hv : v ∈ A.S) :
    ((room A.S v A.k).card:ℝ) ≤ bp (2*A.t/3) := by
  rw [show 2*A.t/3 = A.t/3*(↑(2:ℕ):ℝ) by push_cast;ring,← bp_pow]
  exact room_count A.gap A.speeds hv (by decide) (bp_nn _) (by
    rw [bp_pow,A.kbp,bp_le];push_cast;exact le_of_eq (by ring))

lemma beyond_size {v : ℕ} (hv : v ∈ A.S) :
    ∑ i ∈ remote A.S v A.k, 1/(high v i:ℝ) ≤ 5/bp (A.t/3) :=
  root_tail A.gap A.speeds hv (one_le_bp (by linarith only [A.tb])) (by
    rw [bp_pow,A.kbp,bp_le];push_cast;exact le_of_eq (by ring))

lemma beyond_radius {v : ℕ} (hv : v ∈ A.S) :
    ∑ i ∈ remote A.S v A.R, 1/(high v i:ℝ) ≤ 5/bp (A.t/30) :=
  root_tail A.gap A.speeds hv (one_le_bp (by linarith only [A.tb])) (by
    rw [bp_pow,A.Rbp,bp_le];push_cast;exact le_of_eq (by ring))

end World
end Trio
end Runner
