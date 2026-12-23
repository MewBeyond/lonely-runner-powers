import Orbit.OrderFees

noncomputable section
open Finset
namespace Runner
namespace Sectors

def down (h e m : ℕ) := if m < h ∧ m ≤ e then m else 0
def up (h e m : ℕ) := if m < h ∧ e < m then 1 else 0
def repaired (h e m : ℕ) := m - down h e m + up h e m

lemma repair_orders {h e m : ℕ} (hh : Active h) (hm : 0 < m → h ≤ e+m) :
    down h e m+up h e m ≤ e ∧
    (up h e m ≠ 0 → up h e m = 1 ∧ 0 < e ∧ e+2 ≤ h) ∧
    (0 < repaired h e m → h ≤ repaired h e m) ∧
    repaired h e m+down h e m=up h e m+m := by
  have := hh.le
  unfold repaired down up
  split_ifs <;> omega

def removePart (h d Q : ℕ) := pack Q.primeFactors fun p => down h (ord p d) (ord p Q)
def addPart (h d Q : ℕ) := pack Q.primeFactors fun p => up h (ord p d) (ord p Q)
def newPart (h d Q : ℕ) := pack Q.primeFactors fun p => repaired h (ord p d) (ord p Q)

lemma removeOrd (p h d Q : ℕ) : ord p (removePart h d Q) = down h (ord p d) (ord p Q) := by
  rw [removePart,ord_pack (primeSet _)]
  split
  · rfl
  next e => simp [ord_of_not_mem e,down]

lemma addOrd (p h d Q : ℕ) : ord p (addPart h d Q) = up h (ord p d) (ord p Q) := by
  rw [addPart,ord_pack (primeSet _)]
  split
  · rfl
  next e => simp [ord_of_not_mem e,up]

lemma newOrd (p h d Q : ℕ) : ord p (newPart h d Q) = repaired h (ord p d) (ord p Q) := by
  rw [newPart,ord_pack (primeSet _)]
  split
  · rfl
  next e => simp [ord_of_not_mem e,repaired,up,down]

end Sectors
end Runner
