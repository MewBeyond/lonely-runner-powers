import Orbit.Measured

noncomputable section
open Finset
namespace Runner
def FitsAll (S : Finset ℕ) (k M : ℝ) (I : Schedule) :=
  ∀ v ∈ S, (I v).fits k M v

structure Setup (D : ℕ) (S : Finset ℕ) (k M η T Z e : ℝ) : Prop where
  hd : 0 < D
  hs : PosSet S
  hn : (S.card:ℝ) ≤ k
  hk : 32*M ≤ k
  hm : 1 ≤ M
  aux : Step η T
  hz : 1 ≤ Z
  rare : Few k Z e S

variable {S : Finset ℕ} {f g : Panel} {I J : Schedule}
    {k M η T Z e a b : ℝ} {D : ℕ}

lemma mixed_formula (S : Finset ℕ) (f g : Panel) (I J : Schedule) (a b η T : ℝ) :
    scan η T (distinctProd S (flash f I a) (flash g J b)) =
    ∑ v ∈ S, ∑ w ∈ S, slide η T (fun s => joint v w (f v) (g w) (I v) (J w) ((b-a)*s)) := by
  rw [distinct_scan (flash_readable S f I a) (flash_readable S g J b)]
  simp_rw [sum_slots,flash_atom,joint_components]
  exact sum_congr rfl fun v _ => sum_comm

lemma Setup.mpos (H : Setup D S k M η T Z e) : 0 < M := zero_lt_one.trans_le H.hm
lemma Setup.kpos (H : Setup D S k M η T Z e) : 0 < k :=
  (mul_pos (by norm_num) H.mpos).trans_le H.hk

lemma FitsAll.len_le (L : FitsAll S k M I) (hs : PosSet S) (hm : 0 < M)
    (hk : 32*M ≤ k) : ∀ v ∈ S, (I v).len ≤ 1 :=
  fun v h => (L v h).short (hs v h) hm hk

/-- All error terms are finite. Distinctness is tested before shifting. -/
theorem decorrelate (H : Setup D S k M η T Z e)
    (F : ∀ v ∈ S, Labels D v (f v)) (G : ∀ v ∈ S, Labels D v (g v))
    (L : FitsAll S k M I) (R : FitsAll S k M J) (h : |b-a| ≤ 2) :
    |scan η T (distinctProd S (flash f I a) (flash g J b)) -
       totalMass S f I * totalMass S g J| ≤ errorSum D M η Z e := by
  rw [mixed_formula,totalMass,totalMass,sum_mul_sum,← sum_sub_distrib]
  apply le_trans (abs_sum_le_sum_abs ..)
  apply le_trans _ (total_error H.hs H.kpos H.hn H.hz H.rare H.mpos H.aux.ep D)
  refine sum_le_sum fun v hv => ?_
  rw [← sum_sub_distrib]
  apply le_trans (abs_sum_le_sum_abs ..)
  exact sum_le_sum fun w hw => shift_estimate
    ⟨H.hs _ hv,H.hs _ hw,H.hm,H.hk,L v hv,R w hw⟩ H.hd (F v hv) (G w hw) H.aux h H.hz

end Runner
