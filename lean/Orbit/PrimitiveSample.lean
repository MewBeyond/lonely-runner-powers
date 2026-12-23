import Orbit.ThickNumbers

noncomputable section
open Finset
namespace Runner
namespace Graphs

variable {I S : Finset ℕ} {v : ℕ → ℕ} {i g h : ℕ}

def Primitive (I : Finset ℕ) (y : ℕ → ℕ) :=
  ∀ r : ℕ, (∀ i ∈ I, r ∣ y i) → r = 1

lemma strip (hs : PosSet S) (he : I.Nonempty) (hv : ∀ i ∈ I, v i ∈ S) :
    ∃ (g : ℕ) (y : ℕ → ℕ), 0 < g ∧ Primitive I y ∧
      ∀ i ∈ I, 0 < y i ∧ g*y i = v i := by
  let c := I.gcd v
  have hc : 0 < c := by
    obtain ⟨i,hi⟩ := he
    exact Nat.pos_of_dvd_of_pos (gcd_dvd hi) (hs _ (hv _ hi))
  let y := fun i => v i / c
  have h : ∀ i ∈ I, c*y i = v i := fun _ hi => Nat.mul_div_cancel' (gcd_dvd hi)
  refine ⟨c,y,hc,?_,fun i hi => ⟨?_,h i hi⟩⟩
  · intro r hr
    apply Nat.eq_one_of_dvd_one
    apply Nat.dvd_of_mul_dvd_mul_left hc
    rw [mul_one]
    apply Finset.dvd_gcd
    intro i hi
    rw [← h i hi]
    exact mul_dvd_mul_left _ (hr i hi)
  · exact Nat.pos_of_mul_pos_left (by rw [h i hi];exact hs _ (hv _ hi))

lemma Primitive.thick {y : ℕ → ℕ} (pr : Primitive I y) (hg : 0 < g)
    (hp : ∀ i ∈ I, 0 < y i) (H : ValGap h S)
    (hy : ∀ i ∈ I, g*y i ∈ S) (hi : i ∈ I) : Thick h (y i) := by
  refine ⟨hp i hi,?_⟩
  intro p hi'
  have hp' := primeSet _ p (ord_prime_mem.mp hi')
  obtain ⟨j,hj,hz⟩ : ∃ j ∈ I, ord p (y j) = 0 := by
    by_contra! hh
    exact hp'.ne_one (pr p fun j hj => Nat.dvd_of_mem_primeFactors
      (ord_prime_mem.mp (Nat.pos_of_ne_zero (hh j hj))))
  have hf := H.sep (hy j hj) (hy i hi) p
  rw [ord_mul hg (hp _ hj),ord_mul hg (hp _ hi),hz] at hf
  omega

end Graphs
end Runner
