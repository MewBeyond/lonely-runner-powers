import Orbit.Harmonic

noncomputable section
open Finset
namespace Runner

def vecH (m : ℕ) := ∑ n ∈ Finset.Ico m (2*m), 1/(n:ℝ)

lemma vecH_step {m : ℕ} (hm : 0 < m) : vecH (m+1) ≤ vecH m := by
  let f := fun n : ℕ => 1/(n:ℝ)
  have h := one_div_le_one_div_of_le (by positivity : (0:ℝ) < 2*m)
    (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1))
  have h0 : f (2*m) + f (2*m+1) ≤ f m := by
    unfold f
    push_cast
    linarith only [h,show (1:ℝ)/(2*m)+1/(2*m)=1/m by field_simp;norm_num]
  change ∑ i ∈ Finset.Ico (m+1) (2*(m+1)), f i ≤ ∑ i ∈ Finset.Ico m (2*m), f i
  rw [show 2*(m+1) = 2*m+1+1 by omega,
    sum_Ico_succ_top (by omega),sum_Ico_succ_top (by omega),
    sum_eq_sum_Ico_succ_bot (a:=m) (by omega)]
  linarith

lemma vecH_small {m : ℕ} (hm : 2 ≤ m) : vecH m ≤ 5/6 := by
  induction m,hm using Nat.le_induction with
  | base =>
    change ∑ n ∈ Finset.Ico (2:ℕ) 4, 1/(n:ℝ) ≤ 5/6
    rw [sum_eq_sum_Ico_succ_bot (by decide)]
    norm_num
  | succ n hn ih => exact (vecH_step (by omega)).trans ih

def harmonicSet (J : Finset ℤ) (t : ℝ) := J.filter (fun (i : ℤ) => t < (i:ℝ) ∧ (i:ℝ) < 2*t)
def windowSum (J : Finset ℤ) (t : ℝ) := ∑ i ∈ harmonicSet J t, 1/(i:ℝ)

variable {t : ℝ} {J : Finset ℤ} {i : ℤ}

lemma window_mem (hi : i ∈ harmonicSet J t) : t < (i:ℝ) ∧ (i:ℝ) < 2*t :=
  (mem_filter.mp hi).2
lemma window_small (hu : t ≤ 1) (hi : i ∈ harmonicSet J t) : i = 1 := by
  obtain ⟨l,r⟩ := window_mem hi
  have h0 : (0:ℤ) < i := by exact_mod_cast (show (0:ℝ) < i by linarith)
  have h1 : i < (2:ℤ) := by exact_mod_cast (show (i:ℝ) < 2 by linarith)
  omega

lemma window_mid (hl : 1 ≤ t) (hu : t ≤ 3/2) (hi : i ∈ harmonicSet J t) : i = 2 := by
  obtain ⟨l,r⟩ := window_mem hi
  have h0 : (1:ℤ) < i := by exact_mod_cast (show (1:ℝ) < i by linarith)
  have h1 : i < (3:ℤ) := by exact_mod_cast (show (i:ℝ) < 3 by linarith)
  omega

lemma window_large (hl : 1 ≤ t) (J : Finset ℤ) : windowSum J t ≤ 5/6 := by
  let m := ⌊t⌋₊ + 1
  have hm : 2 ≤ m := Nat.succ_le_succ (Nat.le_floor (by simpa))
  have hsub : harmonicSet J t ⊆ (Finset.Ico m (2*m)).image (Nat.cast : ℕ → ℤ) := by
    intro i hi
    obtain ⟨l,r⟩ := window_mem hi
    have hi' : 0 < i := by exact_mod_cast (show (0:ℝ) < i by linarith)
    refine mem_image.mpr ⟨i.toNat,mem_Ico.mpr ⟨?_,?_⟩,Int.toNat_of_nonneg hi'.le⟩
    · have h : (⌊t⌋₊:ℤ) < i := by exact_mod_cast (Nat.floor_le (show 0 ≤ t by linarith)).trans_lt l
      omega
    have h : i < (2:ℤ)*((⌊t⌋₊:ℤ)+1) := by
      exact_mod_cast (show (i:ℝ) < 2*((⌊t⌋₊:ℝ)+1) by linarith [Nat.lt_floor_add_one t])
    omega
  unfold windowSum
  apply le_trans (sum_le_sum_of_subset_of_nonneg hsub ?_)
  · rw [sum_image (Nat.cast_injective (R:=ℤ)).injOn]
    simp only [Int.cast_natCast]
    exact vecH_small hm
  intro i hi _
  obtain ⟨n,_,rfl⟩ := mem_image.mp hi
  positivity

def loss (t : ℝ) : ℝ :=
  if t < 1/2 then 1 else if t ≤ 1 then 0 else if t < 3/2 then 1/2 else 1/6

lemma loss_range (t : ℝ) : 0 ≤ loss t ∧ loss t ≤ 1 := by
  unfold loss;split_ifs <;> norm_num

lemma window_one (i : ℤ) (J : Finset ℤ) (h : ∀ j ∈ harmonicSet J t, j = i)
    (hi : 0 ≤ i) : windowSum J t ≤ 1/(i:ℝ) := by
  have hs : harmonicSet J t ⊆ {i} := fun j hj => mem_singleton.mpr (h j hj)
  refine (sum_le_sum_of_subset_of_nonneg hs ?_).trans (sum_singleton ..).le
  intro j hj _
  rw [mem_singleton.mp hj]
  positivity

lemma window_loss (J : Finset ℤ) (t : ℝ) : windowSum J t ≤ 1 - loss t := by
  unfold loss
  split
  next h =>
    have e : harmonicSet J t = ∅ := by
      apply eq_empty_of_forall_notMem
      intro i hi
      have eq := window_small (by linarith) hi
      have hc := (window_mem hi).2
      rw [eq,Int.cast_one] at hc
      linarith
    simp [windowSum,e]
  split
  next h =>
    simpa using window_one 1 J (fun _ hi => window_small h hi) (by norm_num)
  next h =>
    split
    next l =>
      have hh := window_one 2 J (fun _ hi => window_mid (le_of_not_ge h) l.le hi) (by norm_num)
      push_cast at hh
      linarith
    linarith [window_large (le_of_not_ge h) J]

lemma pulse_loss (k : ℝ) (v w : ℕ) (t : ℝ) :
    pulse k (1/2) 1 0 v w t ≤ 1-loss t := by
  refine le_trans (le_of_eq ?_) (window_loss (bank k (1/2) 0 v w) t)
  rw [pulse,windowSum,harmonicSet,sum_filter]
  apply sum_congr rfl
  intro j _
  rw [label_zero]
  split
  next h => exact place_inside ⟨by linarith,by linarith⟩
  next h =>
    apply place_outside
    rintro ⟨hl,hr⟩
    exact h ⟨by linarith,by linarith⟩

end Runner
