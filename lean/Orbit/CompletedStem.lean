import Orbit.CompletedChart

noncomputable section
open Finset
namespace Runner
namespace Twelve.Coeff
variable {p A b c : ℕ} (D : Coeff p)

lemma makeStem (hb : 0 < b) (hc : 0 < c) (ha : A=b+c) (h₀ : ord p c = 0)
    (t : D.A.K) (ht : t^4 = -(b:D.A.K)/(c:D.A.K)) :
    Stem D.cover (ord p A) (ord p (A*(b*c))) t := by
  have hA : 0 < A := ha.symm ▸ Nat.add_pos_left hb c
  have nb : (b:D.A.K) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have nc : (c:D.A.K) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  have nA : (A:D.A.K) ≠ 0 := Nat.cast_ne_zero.mpr hA.ne'
  have n₄ : t^4 ≠ 0 := ht.symm ▸ div_ne_zero (neg_ne_zero.mpr nb) nc
  have delta : 1-t^4 = (A:D.A.K)/c := by
    rw [ht,ha,Nat.cast_add]
    field_simp;ring
  have e : ∀ x : D.A.K, x ≠ 0 → D.A.v (x/c) = D.A.v x-D.A.v c :=
    fun _ h => D.model.value_div h nc
  refine ⟨fun h => n₄ (by simp [h]),delta.symm ▸ div_ne_zero nA nc,?_,?_,?_⟩
  · change D.A.v (t^4) = ((ord p (A*(b*c))-ord p A : ℕ):ℝ)
    rw [ht,e _ (neg_ne_zero.mpr nb),D.A.neg,D.at_nat b hb,D.at_nat c hc,
      ord_mul hA (Nat.mul_pos hb hc),ord_mul hb hc,h₀]
    simp
  · change D.A.v ((1:D.A.K)-((t:D.A.K)^4:D.A.K)) = ord p A
    rw [delta,e _ nA,D.at_nat A hA,D.at_nat c hc,h₀]
    simp
  change D.model.LogOK (rationalLoss (ord p A)) (t^4)
  have r : 0 ≤ rationalLoss (ord p A) := by unfold rationalLoss;split <;> norm_num
  have hbd : ord p b ≠ 0 → 1 ≤ rationalLoss (ord p A) := by
    intro hb'
    unfold rationalLoss
    split
    · exact le_rfl
    next h =>
      exfalso
      have hp := Nat.mem_primeFactors.mp (ord_prime_mem.mp (Nat.pos_of_ne_zero hb'))
      have ha' := Nat.mem_primeFactors.mp (ord_prime_mem.mp (Nat.pos_of_ne_zero h))
      have dv : p ∣ c := (Nat.dvd_add_right hp.2.1).mp (ha ▸ ha'.2.1)
      exact (Nat.ne_of_gt (ord_prime_mem.mpr (Nat.mem_primeFactors.mpr
        ⟨hp.1,dv,hc.ne'⟩))) h₀
  have hm := (D.log_nat b hb r hbd).neg r nb
  have hm' : D.model.LogOK (rationalLoss (ord p A)) (t^4*(c:D.A.K) : D.A.K) := by
    rw [ht,div_mul_cancel₀ _ nc]
    exact hm
  exact hm'.factor (D.log_nat c hc r (by simp [h₀])) r n₄ nc

end Twelve.Coeff
end Runner
