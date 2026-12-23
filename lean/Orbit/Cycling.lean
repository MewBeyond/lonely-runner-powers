import Orbit.UnitActions

noncomputable section
open Finset
namespace Runner
variable {d m n N u D : ℕ}

lemma lift_rotor (hN : 0 < N) (h : d.Coprime (rotor D n)) :
    ∃ t, N.Coprime (rotor D t) ∧ t ≡ n [MOD d] := by
  let P := residual N.primeFactors d
  have hp : Primes P := fun _ h => Nat.prime_of_mem_primeFactors (mem_filter.mp h).1
  have hc : (cycleLen P).Coprime d :=
    Nat.coprime_prod_left_iff.mpr fun p h => (hp p h).coprime_iff_not_dvd.mpr (mem_filter.mp h).2
  obtain ⟨t,ht,ht'⟩ := Nat.chineseRemainder hc 0 n
  refine ⟨t,Nat.coprime_of_dvd fun p pp e g => ?_,ht'⟩
  by_cases h1 : p ∣ d
  · exact (pp.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left h1 h))
      (((rotor_mod ht' D).dvd_iff h1).mp g)
  have h2 : p ∈ P := mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pp,e,hN.ne'⟩,h1⟩
  have h3 : p ∣ t := dvd_trans (cycle_dvd h2) (Nat.modEq_zero_iff_dvd.mp ht)
  exact pp.not_dvd_one ((Nat.dvd_add_left (dvd_mul_of_dvd_right h3 D)).mp
    (show p ∣ 1+D*t from g))

/-- The period of the character with index n. -/
def exactOrder (N d : ℕ) := (range N).filter fun n => red N n = d

lemma order_spec (hN : 0 < N) (n t : ℕ) : N ∣ n*t ↔ red N n ∣ t := by
  have hg := Nat.gcd_pos_of_pos_left n hN
  constructor
  · intro e
    have h : red N n * N.gcd n ∣ (red n N * N.gcd n)*t := by rwa [red_mul,red_mul']
    rw [mul_right_comm (red n N)] at h
    exact (red_cop hN n).dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_right hg h)
  intro e
  rw [← red_mul N n,show n*t = red n N*t*N.gcd n by rw [mul_right_comm,red_mul']]
  exact mul_dvd_mul (dvd_mul_of_dvd_right e _) dvd_rfl

lemma order_eq_iff (hN : 0 < N) :
    red N n = red N m ↔ ∀ t, N ∣ n*t ↔ N ∣ m*t := by
  simp only [order_spec hN]
  exact ⟨fun h _ => by rw [h],fun h => Nat.dvd_antisymm ((h _).mpr dvd_rfl)
    ((h _).mp dvd_rfl)⟩

lemma order_congr (hN : 0 < N) (h : n ≡ m [MOD N]) : red N n = red N m :=
  (order_eq_iff hN).mpr fun t => (h.mul_right t).dvd_iff dvd_rfl

lemma order_mult (hN : 0 < N) (hc : N.Coprime u) (n : ℕ) :
    red N (u*n) = red N n := by
  refine (order_eq_iff hN).mpr fun t => ?_
  rw [mul_assoc]
  exact ⟨hc.dvd_of_dvd_mul_left,fun h => dvd_mul_of_dvd_right h u⟩

lemma sum_order_mult {A : Type*} [AddCommGroup A] (f : ℕ → A) (d : ℕ)
    (hN : 0 < N) (h : ∀ i j, i ≡ j [MOD N] → f i = f j)
    (hc : N.Coprime u) :
    ∑ n ∈ exactOrder N d, f (u*n) = ∑ n ∈ exactOrder N d, f n := by
  simp only [exactOrder,sum_filter]
  have he (n : ℕ) : (if red N n = d then f (u*n) else 0) =
      (if red N (u*n) = d then f (u*n) else 0) := by rw [order_mult hN hc]
  simp_rw [he]
  refine sum_mult_index (fun n => if red N n = d then f n else 0) N ?_ hc
  intro i j e
  dsimp only
  rw [h _ _ e,order_congr hN e]

end Runner
