import Orbit.FourWeights

noncomputable section
open Finset
namespace Runner
namespace Directions

variable {M h n : ℕ}

lemma in_box {x : Quad} (hh : 0 < h) (hs : rebuild h x ≤ M)
    (ha : 0 < x.1) (hb : 0 < x.2.1) (hc : 0 < x.2.2.1) (hd : 0 < x.2.2.2) :
    x ∈ box₄ M := by
  have H : 0 < rebuild h x := by rw [rebuild];positivity
  simp only [box₄,mem_product,mem_Icc]
  refine ⟨⟨ha,?_⟩,⟨hb,?_⟩,⟨hc,?_⟩,hd,?_⟩
  all_goals
    apply le_trans _ hs
    apply Nat.le_of_dvd H
    rw [rebuild]
  · exact dvd_mul_of_dvd_left (dvd_pow_self _ hh.ne') _
  · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _) _
  · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _) _) _
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
    (dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _) _) _

lemma thick_sum (hg : 3 ≤ h) (he : h ≤ 4) {I : Finset ℕ}
    (ht : ∀ n ∈ I, Thick h n) (hm : ∀ n ∈ I, n ≤ M) :
    ∑ n ∈ I, weight h n ≤ (1+Real.log M)*125 := by
  have hr : I.image (pieces h) ⊆ box₄ M := by
    intro x hx
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hx
    exact in_box (h:=h) (by omega) ((pieces_exact hg he (ht n hn)).trans_le (hm n hn))
      (lead_pos ..) (tail_pos ..) (tail_pos ..) (tail_pos ..)
  have hi : Set.InjOn (pieces h) ↑I := by
    intro n hn m hm e
    exact (pieces_exact hg he (ht _ hn)).symm.trans ((congrArg (rebuild h) e).trans
      (pieces_exact hg he (ht _ hm)))
  refine le_trans ?_ ((sum_le_sum_of_subset_of_nonneg (f:=fee) hr
    (fun x _ _ => fee_nn x)).trans (fee_box M))
  rw [sum_image hi]
  refine sum_le_sum fun n hn => ?_
  have e := rebuild_fee hg he (x:=pieces h n) (lead_pos ..) (tail_pos ..) (tail_pos ..) (tail_pos ..)
  rwa [pieces_exact hg he (ht n hn)] at e

end Directions
end Runner
