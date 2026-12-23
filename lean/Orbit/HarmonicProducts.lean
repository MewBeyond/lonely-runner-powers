import Orbit.HarmonicCount
import Orbit.FactorialMeans

noncomputable section
open Finset
namespace Runner
namespace Trio.Cover

variable {N i j l : ℕ} {P : Cover N i} {Q : Cover N j} {T : Cover N l} {r : ℝ}

lemma double_series (P : Cover N i) (Q : Cover N j) (t : ℝ) :
    (↑(P.x t*Q.x t):ℂ) = ∑ q ∈ duoBox N, P.a q.1*Q.a q.2 * spin (pairDir i j q) t := by
  rw [Complex.ofReal_mul,P.expansion,Q.expansion,harmonicSum,harmonicSum,duoBox,sum_product,sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun y _ => by rw [pairDir,← spin_add];ring

lemma triple_series (P : Cover N i) (Q : Cover N j) (T : Cover N l) (t : ℝ) :
    (↑(P.x t*Q.x t*T.x t):ℂ) = ∑ q ∈ box N,
      P.a q.1*Q.a q.2.1*T.a q.2.2 * spin (dir i j l q) t := by
  rw [mul_assoc,Complex.ofReal_mul,P.expansion,double_series,harmonicSum,box,sum_product,sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  dsimp only [pairDir,dir]
  simp only [← spin_add]
  ring

lemma double_bound (hp : ∀ n ∈ band N, ‖P.a n‖ ≤ r) (hq : ∀ n ∈ band N, ‖Q.a n‖ ≤ r) :
    correlate P.x Q.x ≤ ‖P.a 0‖ * ‖Q.a 0‖ + (twoRows N i j).card * r^2 := by
  rw [← norm_mul]
  have hg := (norm_nonneg _).trans (hp 0 (zero_mem_band _))
  refine count_harmonics (F:=fun t => P.x t*Q.x t) (fun t => mul_nonneg (P.nn _) (Q.nn _))
    (duo_zero N) (fun q => P.a q.1*Q.a q.2) _ (pairDir_zero ..) (P.double_series Q)
    (r:=r^2) ?_
  intro q hq'
  obtain ⟨h1,h2⟩ := mem_product.mp hq'
  rw [norm_mul,sq]
  exact mul_le_mul (hp _ h1) (hq _ h2) (norm_nonneg _) hg

lemma triple_bound (hp : ∀ n ∈ band N, ‖P.a n‖ ≤ r)
    (hq : ∀ n ∈ band N, ‖Q.a n‖ ≤ r) (ht : ∀ n ∈ band N, ‖T.a n‖ ≤ r) :
    triple P.x Q.x T.x ≤ ‖P.a 0‖ * ‖Q.a 0‖ * ‖T.a 0‖ + (allRows N i j l).card * r^3 := by
  rw [← norm_mul,← norm_mul]
  have hg := (norm_nonneg _).trans (hp 0 (zero_mem_band _))
  refine count_harmonics (F:=fun t => P.x t*Q.x t*T.x t)
    (fun t => mul_nonneg (mul_nonneg (P.nn _) (Q.nn _)) (T.nn _))
    (box_zero N) (fun q => P.a q.1*Q.a q.2.1*T.a q.2.2) _ (dir_zero ..) (P.triple_series Q T)
    (r:=r^3) ?_
  intro q h
  obtain ⟨h1,h'⟩ := mem_product.mp h
  obtain ⟨h2,h3⟩ := mem_product.mp h'
  rw [norm_mul,norm_mul,pow_succ,sq]
  exact mul_le_mul (mul_le_mul (hp _ h1) (hq _ h2) (norm_nonneg _) hg)
    (ht _ h3) (norm_nonneg _) (mul_nonneg hg hg)

end Trio.Cover
end Runner
