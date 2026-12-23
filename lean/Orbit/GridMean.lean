import Orbit.Boundary

noncomputable section
open Finset
namespace Runner
namespace Trio
variable {F : Signal} {C : ℝ} {d : ℕ}

lemma grid_ok (h : Tame F) (d : ℕ) : Tame (gridSum d F) :=
  Tame.sum (F:=fun i x => F (mesh x d i)) fun i _ =>
    h.comp (u:=fun x => mesh x d i) (by unfold mesh;fun_prop)

lemma grid_integral (h : Tame F) (hd : 0 < d) (x : ℝ) (n : ℕ) :
    avg 0 (1/d) (fun t => ∑ i ∈ range n, F (mesh (x+t) d i)) =
    avg x (x+n/(d:ℝ)) F := by
  have hp : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  induction n with
  | zero => simp [avg]
  | succ n ih =>
    have h1 : Tame (fun t => ∑ i ∈ range n, F (mesh (x+t) d i)) :=
      Tame.sum (F:=fun i t => F (mesh (x+t) d i)) fun i _ =>
        h.comp (u:=fun t => mesh (x+t) d i) (by unfold mesh;fun_prop)
    have h2 := h.comp (u:=fun t => mesh (x+t) d n) (by unfold mesh;fun_prop)
    simp only [sum_range_succ]
    rw [avg_add (h1.band ..) (h2.band ..),ih]
    have he (t : ℝ) : mesh (x+t) d n = (x+n/(d:ℝ))+t := by rw [mesh];ring
    simp_rw [he]
    rw [avg_translate (by positivity),add_zero,Nat.cast_succ,add_div (n:ℝ),← add_assoc x,
      avg_join (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity))
        (h.band ..) (h.band ..)]

lemma grid_identity (h : Tame F) (p : Function.Periodic F 1) (hd : 0 < d) (x : ℝ) :
    avg 0 (1/d) (fun t => gridSum d F (x+t)) = mean F := by
  unfold gridSum
  rw [grid_integral h hd x,div_self (Nat.cast_ne_zero.mpr hd.ne')]
  exact (turn_period p _).symm

lemma Local.grid_diff (h : Local C F) (hd : 0 < d) (x : ℝ)
    (u : ℝ) (hu : u ∈ Set.Ioo (0:ℝ) (1/d)) :
    |gridSum d F (x+u) - gridSum d F x| ≤ 24*C := by
  obtain ⟨E,hE,G⟩ := h.layer (1/d) (by positivity)
  rw [gridSum,gridSum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans (le_trans (sum_le_sum ?_) (hE.grid d hd rfl x))
  intro i _
  by_cases h0 : F (mesh x d i)=F (mesh (x+u) d i)
  · rw [h0,sub_self,abs_zero];exact hE.nn _
  have ht : |mesh x d i-mesh (x+u) d i| ≤ 1/(d:ℝ) := by
    rw [mesh,mesh,add_sub_add_right_eq_sub,sub_add_cancel_left,abs_neg,abs_of_pos hu.1]
    exact hu.2.le
  refine le_trans ?_ (G _ _ ht h0)
  exact abs_le.mpr ⟨by linarith [h.nn (mesh (x+u) d i),h.le (mesh x d i)],
    by linarith [h.le (mesh (x+u) d i),h.nn (mesh x d i)]⟩

lemma Local.grid_error (h : Local C F) (hd : 0 < d) (x : ℝ) :
    |gridSum d F x - d*mean F| ≤ 24*C := by
  have g := avg_error (by positivity : (0:ℝ) ≤ 1/d)
    (((grid_ok h.ok d).comp (u:=fun t => x+t) (by fun_prop)).band ..) (h.grid_diff hd x)
  rw [grid_identity h.ok h.per hd,sub_zero] at g
  have hp := Nat.cast_pos (α:=ℝ) |>.mpr hd
  have e := mul_le_mul_of_nonneg_left g hp.le
  conv at e => lhs;lhs;rw [← abs_of_pos hp]
  rw [← abs_mul,mul_sub,← mul_assoc,mul_one_div_cancel hp.ne',
    one_mul,← mul_assoc,mul_one_div_cancel hp.ne',one_mul,abs_sub_comm] at e
  exact e

end Trio
end Runner
