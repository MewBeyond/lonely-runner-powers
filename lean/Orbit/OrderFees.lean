import Orbit.SectorSigns

noncomputable section
open Finset
namespace Runner
namespace Sectors

/-- At a prime used in the repair, the numerator has a small positive order. -/
def Repairable (h n F : ℕ) :=
  0 < F ∧ ∀ p, ord p F ≠ 0 → ord p F=1 ∧ 0 < ord p n ∧ ord p n + 2 ≤ h

lemma free_repair (h n : ℕ) : Repairable h n 1 := by simp [Repairable,ord]

variable {h t a b f : ℕ}

lemma local_bill (hh : Active h)
    (ht : t ≠ 0 → t=1 ∧ (a+2 ≤ b ∨ b+h ≤ a+1))
    (hf : f ≠ 0 → f=1 ∧ 0 < a-b ∧ a-b+2 ≤ h) :
    2*h*(cut h t (a-b)+cut h t (b-a))+2*pay h*t+2*f+
      (if h=3 then (b-a)%3 else 0) ≤ 2*((a-b)+(b-a)) := by
  unfold cut pay
  rcases hh with rfl|rfl <;> norm_num <;> omega

variable {p Z i F : ℕ} {S : Finset ℕ}

lemma local_payment (hh : Active h) (H : ValGap h S) (hi : i ∈ S)
    (ha : 0 < i) (hz : 0 < Z) (hr : Repairable h (red i Z) F) (p : ℕ) :
    2*h*(cut h (bit h S Z i p) (ord p (red i Z))+
      cut h (bit h S Z i p) (ord p (red Z i)))+
      2*pay h * bit h S Z i p+2*ord p F+ord p (res h (red Z i)) ≤
      2*(ord p (red i Z)+ord p (red Z i)) := by
  have e := hr.2 p
  rw [ord_red ha hz] at e
  rw [ord_res,ord_red ha hz,ord_red hz ha]
  exact local_bill hh (bit_bound H hi p Z) e

end Sectors
end Runner
