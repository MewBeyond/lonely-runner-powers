import Orbit.SectorDecode

noncomputable section
open Finset
namespace Runner
namespace Sectors

def bag (h : ℕ) (S : Finset ℕ) (Z i n : ℕ) :=
  pack n.primeFactors fun p => cut h (bit h S Z i p) (ord p n)
def word (h : ℕ) (S : Finset ℕ) (Z i : ℕ) :=
  (bag h S Z i (red i Z),bag h S Z i (red Z i))
def resources (h : ℕ) (S : Finset ℕ) (Z i : ℕ) :=
  (word h S Z i).1 * (word h S Z i).2
def zone (h : ℕ) (S : Finset ℕ) (Z : ℕ) (P : Finset ℕ) (i : ℕ) :=
  P.filter (marked h S Z i)
def Shields (S : Finset ℕ) (Z : ℕ) (P : Finset ℕ) :=
  Primes P ∧ ∀ p, isolated S Z p → p ∈ P

variable {P Q S : Finset ℕ} {Z i j n h : ℕ}

lemma bag_pos (h S Z i n) : 0 < bag h S Z i n := pack_pos (primeSet _) _
lemma resources_pos (h S Z i) : 0 < resources h S Z i :=
  mul_pos (bag_pos ..) (bag_pos ..)

lemma ord_bag (h S Z i n p) :
    ord p (bag h S Z i n) = cut h (bit h S Z i p) (ord p n) := by
  rw [bag,ord_pack (primeSet _)]
  by_cases e : p ∈ n.primeFactors
  · rw [if_pos e]
  simp [e,ord_of_not_mem e,cut]

lemma ord_resources (h S Z i p) :
    ord p (resources h S Z i) =
    cut h (bit h S Z i p) (ord p (red i Z)) + cut h (bit h S Z i p) (ord p (red Z i)) := by
  rw [resources,word,ord_mul (bag_pos ..) (bag_pos ..),ord_bag,ord_bag]

lemma Shields.eq_bit (ha : Shields S Z P) (h i p : ℕ) :
    (if p ∈ zone h S Z P i then 1 else 0 : ℕ) = bit h S Z i p := by
  have hh : p ∈ zone h S Z P i ↔ marked h S Z i p :=
    ⟨fun g => (mem_filter.mp g).2,fun g => mem_filter.mpr ⟨ha.2 _ g.1,g⟩⟩
  simp only [bit,hh]

lemma read_word (ha : Shields S Z P) (hp : PosSet S) (hz : 0<Z) (hh : Active h)
    (H : ValGap h S) (hi : i ∈ S) (hj : j ∈ S)
    (hg : zone h S Z P i = zone h S Z P j) (e : word h S Z i = word h S Z j) :
    i=j := by
  have hi' := hp i hi
  have hj' := hp j hj
  apply Nat.factorization_inj hi'.ne' hj'.ne'
  ext p
  have e1 := congrArg (fun r => ord p r.1) e
  have e2 := congrArg (fun r => ord p r.2) e
  simp only [word,ord_bag,ord_red hi' hz,ord_red hj' hz,ord_red hz hi',ord_red hz hj'] at e1 e2
  have eb : bit h S Z i p = bit h S Z j p := by
    rw [← ha.eq_bit,← ha.eq_bit,hg]
  exact le_antisymm (decode hh H hj hi eb.symm e1.symm e2.symm)
    (decode hh H hi hj eb e1 e2)

end Sectors
end Runner
