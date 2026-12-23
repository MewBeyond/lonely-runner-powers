import Orbit.ArchimedeanX
import Orbit.PrimeLogs
import Orbit.ThickNumbers

noncomputable section
open Finset
namespace Runner
namespace Twelve

/-- Positive primitive sum with largest term A. -/
structure SumData (A B C : ℕ) : Prop where
  equation : A=B+C
  pb : 0 < B
  pc : 0 < C
  ab : A.Coprime B
  ac : A.Coprime C
  bc : B.Coprime C

def Inputs (A B C : ℕ) := insert 2 (insert 3 (A*(B*C)).primeFactors)

def Available (p a m : ℕ) (g : ℝ) :=
  if m = 1 ∨ m = 2 then Test p a m g else Rates p a m g

/-- Use the X comparison in O, Sections 3–6, on A=B+C. At each
prime retain a place of smallest mean, and at orders one or two
an adjacent pair of smallest mean at that place. The target cancels.
The supplied height is the mean root for |A|/M = 1. -/
def O : Prop :=
  ∀ A B C : ℕ, SumData A B C →
    ∃ (Z : ℝ) (g : ℕ → ℝ), MeanRoot A B C Z ∧
      (∀ p ∈ Inputs A B C, Available p (ord p A) (ord p (A*(B*C))) (g p)) ∧
      ∑ p ∈ Inputs A B C, g p*Real.log p <
        Real.log A/12 + Real.log Z/2 + Real.log 3/4 - 31891/100000

namespace SumData
variable {A B C : ℕ} (h : SumData A B C)
include h

lemma pa : 0 < A := by rw [h.equation];exact add_pos h.pb h.pc
lemma total_pos : 0 < A*(B*C) := Nat.mul_pos h.pa (Nat.mul_pos h.pb h.pc)

lemma orders (p : ℕ) : ord p A = 0 ∨ ord p A = ord p (A*(B*C)) := by
  by_cases he : ord p A = 0
  · exact Or.inl he
  right
  have ha := Nat.mem_primeFactors.mp (ord_prime_mem.mp (Nat.pos_of_ne_zero he))
  have hd : ¬p ∣ B*C := by
    intro hp
    have he := Nat.dvd_gcd ha.2.1 hp
    rw [(h.ab.mul_right h.ac).gcd_eq_one] at he
    exact ha.1.not_dvd_one he
  rw [ord_mul h.pa (Nat.mul_pos h.pb h.pc),
    show ord p (B*C) = 0 from Nat.factorization_eq_zero_of_not_dvd hd,add_zero]

lemma local_bound (p : ℕ) {g : ℝ} (hg : Available p (ord p A) (ord p (A*(B*C))) g) :
    G*ord p A-g ≤ 3/8*(defect (ord p (A*(B*C))):ℝ) + extras p := by
  unfold Available at hg
  split at hg
  next e => exact low_loss ⟨e,h.orders p⟩ hg
  next e => exact other_loss (h.orders p) (by omega) hg

end SumData
end Twelve
end Runner
