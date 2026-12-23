import Orbit.Centers

noncomputable section
open Finset
namespace Runner

def factor (thin : Bool) : ℝ := if thin then 1 else 2^20
def gain (z : ℝ) := z ^ (2/9:ℝ)
def thickness (f g : ℕ) : ℝ := (red f g : ℝ) * (red g f : ℝ)
def edgeWt (thin : Bool) (e : ℕ × ℕ) :=
  if thin then mask (red e.1 e.2) * mask (red e.2 e.1) else 1

lemma factor_pos (thin : Bool) : 0 < factor thin := by cases thin <;> norm_num [factor]
lemma gain_nn {z : ℝ} (hz : 0 ≤ z) : 0 ≤ gain z := Real.rpow_nonneg hz _
lemma thickness_pos {f g : ℕ} (hf : 0 < f) (hg : 0 < g) : 0 < thickness f g := by
  unfold thickness
  exact mul_pos (by exact_mod_cast red_pos hf g) (by exact_mod_cast red_pos hg f)

variable {S T s t P D : Finset ℕ} {i j u v : ℕ} {n : ℕ → ℕ} {E : Finset (ℕ × ℕ)}
    {thin : Bool} {x y : ℕ → ℝ} {M : ℝ}

lemma pay_bound (H : State S T P s t D) (hP : Primes P)
    (hi : i ∈ s) (hj : j ∈ t) (hu : u ∈ s) (hv : v ∈ t) (n : ℕ → ℕ) :
    pay thin E P D u v ≤
      factor thin * gain (thickness (anchor P D n i) (anchor P D n j)) := by
  have a := thickness_pos (anchor_pos hP D n i) (anchor_pos hP D n j)
  unfold pay
  split
  case isFalse => exact mul_nonneg (factor_pos _).le (gain_nn a.le)
  let L := panel thin D u v
  have h1 : ∏ p ∈ P \ D, L p ≤ 1 := by
    have he : ∀ p ∈ P \ D, L p = face thin p (ord p u) (ord p v) :=
      fun _ hp => if_neg (mem_sdiff.mp hp).2
    rw [prod_congr rfl he]
    exact prod_le_one (fun _ _ => (face_range ..).1) (fun _ _ => (face_range ..).2)
  have h2 : ∀ p ∈ D, L p = bonus thin p *
      ((p:ℝ) ^ vgap (ord p u) (ord p v))^(2/9:ℝ) := by
    intro p hp
    have h0 : 0 ≤ (p:ℝ) := by positivity
    unfold L panel hurdle damp
    rw [if_pos hp,Real.rpow_neg h0,inv_pow,div_inv_eq_mul,
      ← Real.rpow_mul_natCast h0,← Real.rpow_natCast_mul h0,mul_comm (2/9:ℝ)]
  rw [← prod_sdiff H.sub]
  refine (mul_le_of_le_one_left ?_ h1).trans ?_
  · rw [prod_congr rfl h2]
    exact prod_nonneg fun p _ => mul_nonneg (zero_le_one.trans (bonus_ge ..))
      (Real.rpow_nonneg (by positivity) _)
  rw [prod_congr rfl h2, prod_mul_distrib, Real.finset_prod_rpow _ _ (fun _ _ => by positivity)]
  unfold gain thickness
  rw [← Nat.cast_mul,anchor_pack hP H hi hj hu hv,pack,Nat.cast_prod]
  simp only [Nat.cast_pow]
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (prod_nonneg (fun _ _ => by positivity)) _)
  cases thin
  · exact price_prod D
  simp [bonus,factor]

lemma total_initial (H : Win thin E S T P s t D x y M)
    (hE : E ⊆ S ×ˢ T) (hS : PosSet S) (hT : PosSet T) (cs : Covers P S) (ct : Covers P T) :
    ∑ e ∈ E, edgeWt thin e ≤ M * (wt S.card * wt T.card) := by
  let k := pay thin E P ∅
  let u : ℕ → ℝ := fun _ => 1
  have h0 := State.start (H.left_ne.mono H.left) (H.right_ne.mono H.right) P
  have h := score_control (H.top _ _ _ h0) (x:=u) (y:=u) (fun _ _ => zero_le_one)
    (fun _ _ => zero_le_one)
  simp only [u,score,wt_one,mul_one,sum_const,nsmul_eq_mul] at h
  refine le_trans ?_ h
  have ha : ∑ e ∈ E, edgeWt thin e = ∑ e ∈ E, k e.1 e.2 := by
    refine sum_congr rfl ?_
    rintro ⟨i,j⟩ he
    obtain ⟨hi,hj⟩ := mem_product.mp (hE he)
    exact (initial_entry thin he (hS i hi) (hT j hj) (cs i hi) (ct j hj)).symm
  rw [ha]
  exact (sum_le_sum_of_subset_of_nonneg hE
    (f:=fun e => k e.1 e.2) (fun _ _ _ => pay_nn ..)).trans_eq (sum_product ..)

end Runner
