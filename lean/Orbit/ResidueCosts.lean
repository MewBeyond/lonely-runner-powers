import Orbit.ThickNumbers
import Orbit.LogValues

noncomputable section
open Finset
namespace Runner
namespace Sectors

def Active (h : ℕ) := h=3 ∨ h=4
def pay (h : ℕ) := h-2
def discount (h : ℕ) (j : ℕ) : ℝ := if h=3 then j/64 else 0
def cubePart (n : ℕ) := pack n.primeFactors (fun p => ord p n/3)
def res (h n : ℕ) := pack n.primeFactors (fun p => if h=3 then ord p n%3 else 0)

variable {h n m p : ℕ}

lemma Active.ge (h₀ : Active h) : 3 ≤ h := by rcases h₀ with rfl|rfl <;> decide
lemma Active.le (h₀ : Active h) : h ≤ 4 := by rcases h₀ with rfl|rfl <;> decide
lemma Active.pos (h₀ : Active h) : 0 < h := (by decide : 0<3).trans_le h₀.ge

lemma cubePart_pos (n : ℕ) : 0 < cubePart n := pack_pos (primeSet _) _
lemma res_pos (h n : ℕ) : 0 < res h n := pack_pos (primeSet _) _

lemma ord_res (p h n : ℕ) : ord p (res h n) = if h=3 then ord p n%3 else 0 := by
  rw [res,ord_pack (primeSet _)]
  by_cases s : p ∈ n.primeFactors
  · rw [if_pos s]
  simp [s,ord_of_not_mem s]

lemma ord_cubePart (p n : ℕ) : ord p (cubePart n) = ord p n/3 := by
  rw [cubePart,ord_pack (primeSet _)]
  by_cases s : p ∈ n.primeFactors
  · rw [if_pos s]
  simp [s,ord_of_not_mem s]

lemma res_three (hn : 0<n) : cubePart n^3 * res 3 n = n := by
  apply Nat.factorization_inj (mul_pos (pow_pos (cubePart_pos _) _) (res_pos _ _)).ne' hn.ne'
  ext p
  change ord p _=ord p _
  rw [ord_mul (pow_pos (cubePart_pos _) _) (res_pos _ _),ord_res,ord_pow,ord_cubePart,if_pos rfl]
  omega

lemma res_scales (h : ℕ) (hn : 0<n) (hm : 0<m) : res h (n*m) ∣ res h n * m := by
  apply (Nat.factorization_le_iff_dvd (res_pos h _).ne' (mul_pos (res_pos _ _) hm).ne').mp
  intro p
  change ord p _ ≤ ord p _
  rw [ord_res,ord_mul (res_pos _ _) hm,ord_res,ord_mul hn hm]
  split <;> omega

lemma res_four (n : ℕ) : res 4 n=1 := by simp [res,pack]

end Sectors
end Runner
