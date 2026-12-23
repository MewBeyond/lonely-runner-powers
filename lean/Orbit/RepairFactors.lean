import Orbit.RepairOrders

noncomputable section
open Finset
namespace Runner
namespace Sectors

/-- The removed and added factors are both drawn from the row divisor. -/
theorem repair_factors {h d Q : ℕ} (hh : Active h) (hd : 0 < d) (hq : 0 < Q)
    (ht : Thick h (d*Q)) :
    ∃ E F n, 0 < E ∧ Repairable h d F ∧ E*F ∣ d ∧ Thick h n ∧ n*E = F*Q := by
  have hlo : 0 < removePart h d Q := pack_pos (primeSet _) _
  have hup : 0 < addPart h d Q := pack_pos (primeSet _) _
  have hnew : 0 < newPart h d Q := pack_pos (primeSet _) _
  have hc (p) : 0 < ord p Q → h ≤ ord p d + ord p Q := by
    rw [← ord_mul hd hq]
    intro he
    apply ht.2
    rw [ord_mul hd hq]
    omega
  have h (p) := repair_orders hh (hc p)
  refine ⟨_,_,_,hlo,⟨hup,?_⟩,?_,⟨hnew,?_⟩,?_⟩
  · intro p
    rw [addOrd]
    exact (h p).2.1
  · apply (Nat.factorization_le_iff_dvd (mul_pos hlo hup).ne' hd.ne').mp
    intro p
    change ord p _ ≤ ord p _
    rw [ord_mul hlo hup,removeOrd,addOrd]
    exact (h p).1
  · intro p
    rw [newOrd]
    exact (h p).2.2.1
  · apply Nat.factorization_inj (mul_pos hnew hlo).ne' (mul_pos hup hq).ne'
    ext p
    change ord p _ = ord p _
    rw [ord_mul hnew hlo,ord_mul hup hq,newOrd,removeOrd,addOrd]
    exact (h p).2.2.2

end Sectors
end Runner
