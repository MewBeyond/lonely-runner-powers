import Orbit.Gaps

noncomputable section
open Finset
namespace Runner
/-- A positive integer all of whose nonzero orders are at least h. -/
def Thick (h n : ℕ) := 0 < n ∧ ∀ p, 0 < ord p n → h ≤ ord p n

variable {n h W D R p : ℕ} {S : Finset ℕ}

lemma primeSet (n : ℕ) : Primes n.primeFactors := fun _ hp => Nat.prime_of_mem_primeFactors hp
lemma pack_full (hn : 0 < n) : pack n.primeFactors (fun p => ord p n) = n := by
  have h := Nat.factorization_prod_pow_eq_self hn.ne'
  rwa [Finsupp.prod,Nat.support_factorization] at h

lemma Thick.portion (t : Thick h n) (hs : S ⊆ n.primeFactors) :
    Thick h (pack S (fun q => ord q n)) := by
  have hp := (primeSet n).sub hs
  refine ⟨pack_pos hp _,fun p => ?_⟩
  rw [ord_pack hp]
  split
  · exact t.2 p
  simp

structure Split (h W n D R : ℕ) : Prop where
  initial : Thick h D
  rest : Thick h R
  whole : n = D*R
  small : 2*D ≤ W^2
  left : 1 < R
  decisive : ∀ p ∈ R.primeFactors, W^2 < 2*(D*p^(ord p R))

lemma split_exists (t : Thick h n) (hw : 2 ≤ W) (hb : W^2 < 2*n) :
    ∃ D R, Split h W n D R := by
  let f := fun S => pack S (fun q => ord q n)
  let E := n.primeFactors.powerset.filter fun S => 2*f S ≤ W^2
  have he : ∅ ∈ E := by
    apply mem_filter.mpr
    refine ⟨mem_powerset.mpr (empty_subset _),?_⟩
    simp only [f,pack,prod_empty,mul_one]
    exact le_trans (by decide : 2 ≤ 2^2) (Nat.pow_le_pow_left hw _)
  obtain ⟨S,hs,hm⟩ := exists_maximal (s:=E) ⟨∅,he⟩
  obtain ⟨hS,hW⟩ := mem_filter.mp hs
  have hS := mem_powerset.mp hS
  let I := n.primeFactors \ S
  have hi : I ⊆ n.primeFactors := sdiff_subset
  have h' := t.portion hi
  have h0 : n = f S*f I := by
    rw [mul_comm]
    exact ((prod_sdiff (f:=fun p => p^ord p n) hS).trans (pack_full t.1)).symm
  refine ⟨f S,f I,t.portion hS,h',h0,hW,?_,fun p hp => ?_⟩
  · by_contra! e
    have := Nat.mul_le_mul_left (f S) e
    rw [mul_one,← h0] at this
    omega
  have ho : ord p (f I) = if p ∈ I then ord p n else 0 :=
    ord_pack ((primeSet _).sub hi) _ _
  have hin : p ∈ I := by
    have hq := ord_prime_mem.mpr hp
    by_contra g
    rw [ho,if_neg g] at hq
    omega
  obtain ⟨hn,hg⟩ := mem_sdiff.mp hin
  rw [ho,if_pos hin]
  by_contra! e
  have hh : insert p S ∈ E := by
    apply mem_filter.mpr
    refine ⟨mem_powerset.mpr (insert_subset hn hS),?_⟩
    rw [show f (insert p S) = p^ord p n * f S from prod_insert hg,mul_comm (p^_)]
    exact e
  exact hg (hm hh (subset_insert _ _) (mem_insert_self ..))

end Runner
