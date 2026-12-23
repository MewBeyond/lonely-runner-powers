import Orbit.Collision

noncomputable section
open Finset
namespace Runner
namespace Trio.World

variable {A : World} {s x : ℝ} {b : Bool} {i j w : ℕ}

lemma common_near (hi : i ∈ A.S) (hj : j ∈ A.S)
    (h : w ∈ A.near i) (g : w ∈ A.near j) : (high i j:ℝ) ≤ A.R := by
  obtain ⟨hw,hu⟩ := near_iff.mp h
  have hv := (near_iff.mp g).2
  rw [high_swap] at hv
  have he := high_tri (A.speeds _ hi) (A.speeds _ hw) (A.speeds _ hj)
  exact le_trans (by rw [pow_two];exact_mod_cast (he.trans (Nat.mul_le_mul hu hv)) :
    (high i j:ℝ) ≤ (A.B:ℝ)^2) A.BR.le

lemma near_swap (hi : i ∈ A.S) (h : j ∈ A.near i) : i ∈ A.near j :=
  near_iff.mpr ⟨hi,(high_swap ..).trans_le (near_iff.mp h).2⟩

lemma between_of_elected (hj : j ∈ A.S)
    (h : A.elect s i x) (g : A.elect s j x) (lt : j < i)
    (e : ¬ A.apart i j) : j ∈ A.between i := by
  have hu : A.B < high i j := lt_of_not_ge fun hg =>
    h.2 j (near_iff.mpr ⟨hj,hg⟩) lt g.1
  exact between_iff.mpr ⟨hj,lt,Nat.cast_lt.mpr hu,le_of_not_gt e⟩

lemma blocker (h : A.elect s i x) (g : ¬ A.keep s i x) :
    ∃ j ∈ A.between i, A.awake s j x := by
  have he : ¬ ∀ j ∈ A.S, j < i → A.elect s j x → A.apart i j :=
    fun hu => g ⟨h,hu⟩
  push Not at he
  obtain ⟨j,hj,lt,hu,hv⟩ := he
  exact ⟨j,between_of_elected hj h hu lt hv,hu.1⟩

lemma spaced (hi : i ∈ A.S) (hj : j ∈ A.S)
    (h : A.keep s i x) (g : A.keep s j x) (he : i ≠ j) : A.apart i j := by
  rcases he.lt_or_gt with ht|ht
  · exact (A.apart_symm ..).mpr (g.2 i hi ht h.1)
  exact h.2 j hj ht g.1

def conflictsAt (A : World) (s : ℝ) (i : ℕ) (x : ℝ) :=
  ∑ j ∈ A.between i, A.conflict s i j x

lemma conflicts_nn (A : World) (s : ℝ) (i : ℕ) (x : ℝ) : 0 ≤ A.conflictsAt s i x :=
  sum_nonneg fun _ _ => mul_nonneg (bit_nn _) (bit_nn _)

lemma charge_pair (hj : j ∈ A.between i) (h : A.awake s i x) (g : A.awake s j x) :
    1 ≤ A.conflictsAt s i x := by
  have he : A.conflict s i j x = 1 := by rw [conflict,lit,lit,bit_on h,bit_on g,one_mul]
  exact he.ge.trans (single_le_sum (f:=fun j => A.conflict s i j x)
    (fun _ _ => mul_nonneg (bit_nn _) (bit_nn _)) hj)

lemma dropped (h : A.elect s i x) (g : ¬ A.keep s i x) :
    1 ≤ A.conflictsAt s i x := by
  obtain ⟨_,hj,ha⟩ := blocker h g
  exact charge_pair hj h.1 ha

lemma low (hp : A.pairs s x < 1) (hi : i ∈ A.S) : A.conflictsAt s i x < 1 :=
  (single_le_sum (f:=fun i => A.conflictsAt s i x) (fun _ _ => conflicts_nn ..) hi).trans_lt hp

lemma touching (hp : A.pairs s x < 1) (hi : i ∈ A.S) (hj : j ∈ A.S)
    (h : A.awake s i x) (g : A.awake s j x) (hu : (high i j:ℝ) ≤ A.R) :
    j ∈ A.near i := by
  apply near_iff.mpr
  refine ⟨hj,le_of_not_gt fun e => ?_⟩
  have he : (A.B:ℝ) < high i j := Nat.cast_lt.mpr e
  rcases lt_trichotomy i j with h1|h1|h1
  · rw [high_swap] at he hu
    exact (low hp hj).not_ge (charge_pair (between_iff.mpr ⟨hi,h1,he,hu⟩) g h)
  · subst j
    exact e.not_ge (near_iff.mp (self_near hi)).2
  exact (low hp hi).not_ge (charge_pair (between_iff.mpr ⟨hj,h1,he,hu⟩) h g)

lemma represents (hp : A.pairs s x < 1) (hi : i ∈ A.S) (h : A.hit s b i x) :
    ∃ j ∈ A.S, A.keep s j x ∧ A.witnessAt s j x b := by
  classical
  have ha : A.awake s i x := by cases b; exacts [.inl h,.inr h]
  let M := (A.near i).filter (fun j => A.awake s j x)
  have hM : M.Nonempty := ⟨i,mem_filter.mpr ⟨self_near hi,ha⟩⟩
  let j := M.min' hM
  obtain ⟨hj,g⟩ := mem_filter.mp (M.min'_mem hM)
  have hu := (near_iff.mp hj).1
  have he : A.elect s j x := by
    refine ⟨g,fun w hw lt hw' => ?_⟩
    have h1 := (near_iff.mp hw).1
    have h2 := common_near hi h1 hj (near_swap hu hw)
    have h3 := touching hp hi h1 ha hw' h2
    exact lt.not_ge (M.min'_le w (mem_filter.mpr ⟨h3,hw'⟩))
  have hk : A.keep s j x := by
    by_contra hh
    exact (low hp hu).not_ge (dropped he hh)
  exact ⟨j,hu,hk,i,near_swap hi hj,h⟩

lemma disjoint_neighborhoods (hi : i ∈ A.S) (hj : j ∈ A.S)
    (h : A.keep s i x) (g : A.keep s j x)
    (h1 : w ∈ A.near i) (h2 : w ∈ A.near j) : i = j := by
  by_contra he
  exact (common_near hi hj h1 h2).not_gt (spaced hi hj h g he)

end Trio.World
end Runner
