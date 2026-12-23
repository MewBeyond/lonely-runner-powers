import Orbit.Fees

noncomputable section
open Finset
namespace Runner
namespace Trio.World

variable {A : World} {s : ℝ} {U : A.System}

lemma Dominates.pay₂ (h : A.Dominates s U) (a b : Hue) :
    A.y s a b ≤ (A.raw s a+extra)*(A.raw s b+extra) + A.duet*(6/A.k:ℝ)^2 := by
  rw [← cap_total,← cap_total,sum_mul,duet,sum_mul,← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  rw [mul_sum,sum_mul,← sum_add_distrib]
  refine le_trans (sum_le_sum (s:=A.S.erase i) fun j hj =>
    h.fee₂ hi (mem_of_mem_erase hj) (mem_erase.mp hj).1.symm a b) ?_
  exact sum_le_sum_of_subset_of_nonneg (erase_subset ..) fun _ hj _ =>
    add_nonneg (mul_nonneg (cap_nn hi s a) (cap_nn hj s b)) (mul_nonneg (fee_nn ..) (sq_nonneg _))

lemma Dominates.pay₃ (h : A.Dominates s U) (a b c : Hue) :
    A.z s a b c ≤ (A.raw s a+extra)*(A.raw s b+extra)*(A.raw s c+extra)
      + A.chorus*(6/A.k:ℝ)^3 := by
  rw [← cap_total,← cap_total,← cap_total,sum_mul,sum_mul,chorus,sum_mul,← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  rw [mul_sum A.S (fun j => A.cap s j b) (A.cap s i a),sum_mul,sum_mul,← sum_add_distrib]
  let f := fun j l => A.cap s i a * A.cap s j b * A.cap s l c +
    A.tripleFee i j l * (6/A.k:ℝ)^3
  have hg (j) (hj : j ∈ A.S) (l) (hl : l ∈ A.S) : 0 ≤ f j l :=
    add_nonneg (mul_nonneg (mul_nonneg (cap_nn hi s a) (cap_nn hj s b)) (cap_nn hl s c))
      (mul_nonneg (tripleFee_nn ..) (by positivity))
  simp only [mul_sum,sum_mul,← sum_add_distrib]
  refine le_trans (b:=∑ j ∈ A.S.erase i, ∑ l ∈ A.S, f j l) ?_
    (sum_le_sum_of_subset_of_nonneg (erase_subset ..) fun j hj _ => sum_nonneg (hg j hj))
  refine sum_le_sum fun j hj => ?_
  obtain ⟨ej,hj'⟩ := mem_erase.mp hj
  refine le_trans (b:=∑ l ∈ (A.S.erase i).erase j, f j l) ?_
    (sum_le_sum_of_subset_of_nonneg ((erase_subset ..).trans (erase_subset ..))
      fun _ hl _ => hg _ hj' _ hl)
  refine sum_le_sum fun l hl => ?_
  obtain ⟨el,hli⟩ := mem_erase.mp hl
  obtain ⟨ei,hl'⟩ := mem_erase.mp hli
  exact h.fee₃ hi hj' hl' ej.symm ei.symm el.symm a b c

lemma added₂ (A : World) (s : ℝ) (a b : Hue) :
    (A.raw s a+extra)*(A.raw s b+extra) ≤ square (A.raw s) a b + dust/2 := by
  unfold square
  have h1 := A.cap_total_bound s a
  have h2 := A.cap_total_bound s b
  unfold extra dust at *
  linarith only [h1,h2]

lemma added₃ (A : World) (s : ℝ) (a b c : Hue) :
    (A.raw s a+extra)*(A.raw s b+extra)*(A.raw s c+extra) ≤ cube (A.raw s) a b c + dust/2 := by
  unfold cube
  have h (u : Hue) := A.cap_total_bound s u
  have g (u : Hue) := A.raw_nn s u
  have h1 := mul_le_mul (h b) (h c) (add_nonneg (g c) extra_pos.le) (by norm_num)
  have h2 := mul_le_mul ((le_add_of_nonneg_right extra_pos.le).trans (h a)) (h c)
    (add_nonneg (g c) extra_pos.le) (by norm_num)
  have h3 := mul_le_mul ((le_add_of_nonneg_right extra_pos.le).trans (h a))
    ((le_add_of_nonneg_right extra_pos.le).trans (h b)) (g b) (by norm_num)
  have he := add_le_add (add_le_add h1 h2) h3
  have hf := mul_le_mul_of_nonneg_left he extra_pos.le
  unfold extra dust at *
  linarith only [hf]

lemma Dominates.upper₂ (h : A.Dominates s U) (a b : Hue) :
    A.y s a b ≤ square (A.raw s) a b + dust := by
  linarith only [h.pay₂ a b,A.added₂ s a b,A.paid₂]

lemma Dominates.upper₃ (h : A.Dominates s U) (g : FewRows A.S A.R A.K A.k) (a b c : Hue) :
    A.z s a b c ≤ cube (A.raw s) a b c + dust := by
  linarith only [h.pay₃ a b c,A.added₃ s a b c,A.paid₃ g]

end Trio.World
end Runner
