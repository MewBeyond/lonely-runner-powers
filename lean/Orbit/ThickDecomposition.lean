import Orbit.ThickNumbers

noncomputable section
open Finset
namespace Runner
namespace Directions

def lead (h n : ℕ) : ℕ :=
  pack n.primeFactors (fun p => ord p n / h - if ord p n % h = 0 then 0 else 1)
def tail (h n r : ℕ) : ℕ :=
  pack n.primeFactors (fun p => if ord p n % h = r then 1 else 0)

variable {p h n r : ℕ}
lemma lead_pos (h n : ℕ) : 0 < lead h n := pack_pos (primeSet _) _
lemma tail_pos (h n r : ℕ) : 0 < tail h n r := pack_pos (primeSet _) _

lemma lead_ord (h n p : ℕ) :
    ord p (lead h n) = ord p n / h - if ord p n % h = 0 then 0 else 1 := by
  rw [lead,ord_pack (primeSet _)]
  by_cases h₀ : p ∈ n.primeFactors
  · rw [if_pos h₀]
  simp [h₀,ord_of_not_mem h₀]

lemma tail_ord (h n p : ℕ) (hr : r ≠ 0) :
    ord p (tail h n r) = if ord p n % h = r then 1 else 0 := by
  rw [tail,ord_pack (primeSet _)]
  by_cases h₀ : p ∈ n.primeFactors
  · rw [if_pos h₀]
  simp [h₀,ord_of_not_mem h₀,Ne.symm hr]

abbrev Quad := ℕ × ℕ × ℕ × ℕ
def pieces (h n : ℕ) : Quad := (lead h n,tail h n 1,tail h n 2,tail h n 3)
def rebuild (h : ℕ) (x : Quad) :=
  x.1^h * (x.2.1^(h+1) * (x.2.2.1^(h+2) * x.2.2.2^(h+3)))

lemma pieces_exact (hg : 3 ≤ h) (he : h ≤ 4) (ht : Thick h n) :
    rebuild h (pieces h n) = n := by
  have h₁ := lead_pos h n
  have h₂ := tail_pos h n 1
  have h₃ := tail_pos h n 2
  have h₄ := tail_pos h n 3
  simp only [rebuild,pieces]
  have hk : 0 < lead h n^h * (tail h n 1^(h+1) *
      (tail h n 2^(h+2) * tail h n 3^(h+3))) := by positivity
  apply Nat.factorization_inj hk.ne' ht.1.ne'
  ext p
  change ord p _ = ord p n
  rw [ord_mul (by positivity) (by positivity),ord_mul (by positivity) (by positivity),
    ord_mul (by positivity) (by positivity),ord_pow,ord_pow,ord_pow,ord_pow,
    lead_ord,tail_ord _ _ _ (by decide),tail_ord _ _ _ (by decide),tail_ord _ _ _ (by decide)]
  have ht' := ht.2 p
  interval_cases h <;> split_ifs <;> omega

end Directions
end Runner
