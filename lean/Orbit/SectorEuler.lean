import Orbit.SectorAverage
import Orbit.PowerSeriesBound
import Orbit.ListIndex

noncomputable section
open Finset
namespace Runner
namespace Sectors

variable {P : Finset ℕ} {N : ℕ} {r : ℝ}

lemma initial_sum (hp : Primes P) (hn : P.card ≤ N) (hr : 0 < r) (hs : r ≤ 1) :
    ∑ p ∈ P, (p:ℝ)^(r-1) ≤ (N:ℝ)^r/r := by
  have h : P.image (indexOf P) ⊆ Icc 1 N := by
    intro n e
    obtain ⟨p,hp',rfl⟩ := mem_image.mp e
    exact Icc_subset_Icc_right hn (indexOf_range hp')
  refine le_trans ?_ ((sum_le_sum_of_subset_of_nonneg (f:=fun p : ℕ => (p:ℝ)^(r-1))
    h (fun p _ _ => Real.rpow_nonneg (Nat.cast_nonneg p) _)).trans (power_sum_short hr hs N))
  rw [sum_image (indexOf_inj P)]
  apply sum_le_sum
  intro p ep
  exact Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr (mem_Icc.mp (indexOf_range ep)).1)
    (Nat.cast_le.mpr (indexOf_le (fun p e => (hp p e).pos) p)) (sub_nonpos.mpr hs)

lemma euler (h : ℕ) (hp : Primes P) (hn : P.card ≤ N)
    (hr : 0 < r) (hs : r ≤ 1) (he : -((pay h:ℝ)/h)=r-1) :
    ∑ Q ∈ P.powerset, factor h Q ≤ Real.exp ((N:ℝ)^r/r) := by
  have e (Q : Finset ℕ) : factor h Q = ∏ p ∈ Q, (p:ℝ)^(r-1) := by
    rw [factor,he,radical,Nat.cast_prod,
      Real.finset_prod_rpow Q (fun p : ℕ => (p:ℝ)) (fun p _ => Nat.cast_nonneg p)]
  simp_rw [e]
  rw [← prod_one_add]
  refine le_trans ?_ (Real.exp_le_exp.mpr (initial_sum hp hn hr hs))
  rw [Real.exp_sum]
  apply prod_le_prod
  · intro p _
    exact add_nonneg zero_le_one (Real.rpow_nonneg (Nat.cast_nonneg p) _)
  intro p _
  rw [add_comm]
  exact Real.add_one_le_exp _

end Sectors
end Runner
