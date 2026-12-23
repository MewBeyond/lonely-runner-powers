import Orbit.Balance

noncomputable section
open Finset
namespace Runner
namespace Trio
open Hue
namespace World
variable {A : World} {i j : ℕ}

def dualMean (A : World) (i j : ℕ) (s : ℝ) :=
  correlate (A.view s false i) (A.view s true j)

def jointCost (A : World) (i j : ℕ) :=
  mean (pulseAt i (A.c i) A.width)*mean (pulseAt j (A.c j) A.width)

lemma dual_read (A : World) (i j : ℕ) :
    Reads (A.dualMean i j) (A.jointCost i j) := by
  let f := pulseAt i (A.c i) A.width
  let g := pulseAt j (A.c j) A.width
  let F := fun (s t : ℝ) => f t*g (t+s)
  have h1 : Tame f := pulse_ok ..
  have h2 : Tame g := pulse_ok ..
  have h3 : Function.Periodic g 1 := pulse_per _ _ _
  have hu : Tame (Function.uncurry F) :=
    (h1.comp (u:=fun p : ℝ × ℝ => p.2) measurable_snd).mul
      (h2.comp (u:=fun p : ℝ × ℝ => p.2+p.1) (by fun_prop))
  have he : A.dualMean i j = (fun s => avg 0 1 (F s)) := by
    funext s
    unfold dualMean correlate mean F f g
    simp only [view_lag,lag,Bool.false_eq_true,if_false,add_zero,if_true]
  rw [he]
  refine ⟨hu.integrate ..,?_⟩
  rw [mean,avg_swap hu]
  have h4 (t : ℝ) : avg 0 1 (fun s => F s t) = f t*mean g := by
    unfold F
    rw [avg_scale,turn_translate h3];rfl
  simp_rw [h4,avg_mul]
  rfl

lemma joint_cost (hi : i ∈ A.S) (hj : j ∈ A.S) :
    A.jointCost i j ≤ (level/A.k)^2 := by
  have g (u) (h : u ∈ A.S) : mean (pulseAt u (A.c u) A.width) ≤ level/A.k :=
    (pulse_upper (A.speeds _ h) _ A.wpos.le).trans_eq (by rw [width];ring)
  rw [sq]
  exact mul_le_mul (g _ hi) (g _ hj) ((read (pulse_ok ..)).nn fun _ => bit_nn _)
    (div_nonneg level_pos.le A.k_nonneg)

lemma both_bound (hi : i ∈ A.S) (s : ℝ) :
    mean (A.marked s i both) ≤ ∑ j ∈ A.near i, ∑ w ∈ A.near i, A.dualMean j w s := by
  let H := fun j w t => A.view s false j t * A.view s true w t
  have h (j) (_ : j ∈ A.near i) (w) (_ : w ∈ A.near i) :
      Reads (H j w) (A.dualMean j w s) :=
    read ((A.view_ok ..).mul (A.view_ok ..))
  have he := Reads.sum (F:=fun j t => ∑ w ∈ A.near i, H j w t)
    (a:=fun j => ∑ w ∈ A.near i, A.dualMean j w s)
    (fun j g => Reads.sum (F:=H j) (a:=fun w => A.dualMean j w s) (h j g))
  refine (read (marked_ok hi s both)).le he fun x => ?_
  have h1 : 0 ≤ ∑ j ∈ A.near i, ∑ w ∈ A.near i, H j w x :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (bit_nn _) (bit_nn _)
  by_cases hp : A.elect s i x ∧ A.tag s i x both
  · refine (bit_on hp).trans_le ?_
    obtain ⟨⟨u,hu,gu⟩,⟨v,hv,gv⟩⟩ := hp.2
    have h2 : H u v x = 1 := (bit_and _ _).symm.trans (bit_on ⟨gu,gv⟩)
    refine (h2.ge.trans (single_le_sum (f:=fun w => H u w x)
      (fun _ _ => mul_nonneg (bit_nn _) (bit_nn _)) hv)).trans ?_
    exact single_le_sum (f:=fun j => ∑ w ∈ A.near i, H j w x)
      (fun _ _ => sum_nonneg fun _ _ => mul_nonneg (bit_nn _) (bit_nn _)) hu
  exact (bit_off hp).trans_le h1

lemma dual_small (A : World) : (A.k:ℝ)*(A.B^2:ℝ)*((A.B:ℝ)^2*(level/A.k)^2) < 1/2 := by
  have he : 2*level^2*(A.B:ℝ)^4 < A.k := by
    rw [A.kbp]
    refine lt_of_le_of_lt (mul_le_mul
      (show 2*level^2 ≤ bp 4 by norm_num [bp,level])
      (pow_le_pow_left₀ A.B_pos.le A.Bcap 4) (by positivity) (bp_nn _)) ?_
    rw [bp_pow,← bp_add,bp_lt]
    push_cast
    linarith only [A.tb]
  have := A.kpos
  field_simp
  linarith only [he]

lemma sparse_both (A : World) : ∃ s, A.raw s both ≤ 1/2 := by
  by_contra! h
  let B := fun j s => ∑ w ∈ A.near j, ∑ l ∈ A.near j, A.dualMean w l s
  let C := fun j => ∑ w ∈ A.near j, ∑ l ∈ A.near j, A.jointCost w l
  have hr (j) (_ : j ∈ A.S) : Reads (B j) (C j) :=
    Reads.sum (F:=fun w s => ∑ l ∈ A.near j, A.dualMean w l s)
      (a:=fun w => ∑ l ∈ A.near j, A.jointCost w l)
      (fun w _ => Reads.sum (F:=A.dualMean w) fun _ _ => A.dual_read ..)
  have he : 1/2 ≤ ∑ j ∈ A.S, C j :=
    (Reads.const _).le (Reads.sum hr) fun s =>
      (h s).le.trans (sum_le_sum fun _ g => both_bound g s)
  apply (not_le.mpr A.dual_small)
  have hc : ∑ j ∈ A.S, C j ≤ ∑ _j ∈ A.S,
      ((A.B:ℝ)^2 * ((A.B:ℝ)^2 * (level/A.k)^2)) := by
    refine sum_le_sum fun j hj => ?_
    have h1 : ((A.near j).card:ℝ) ≤ (A.B:ℝ)^2 := A.neighborhood hj
    have h2 : C j ≤ ∑ _w ∈ A.near j, ∑ _l ∈ A.near j, (level/A.k)^2 :=
      sum_le_sum fun _ a => sum_le_sum fun _ b =>
        joint_cost (near_iff.mp a).1 (near_iff.mp b).1
    simp only [sum_const,nsmul_eq_mul] at h2
    exact h2.trans (by gcongr)
  rw [sum_const,nsmul_eq_mul,A.size,← mul_assoc] at hc
  exact he.trans hc

lemma select_or_done (A : World) :
    1/1000 < A.proportion ∨ ∃ s, A.singles s = aim := by
  by_cases h : ∃ s, aim ≤ A.singles s
  · exact .inr (A.balanced h)
  obtain ⟨s,hb⟩ := A.sparse_both
  exact .inl (A.small_union (le_of_not_ge fun g => h ⟨s,g⟩) hb)

end World
end Trio
end Runner
