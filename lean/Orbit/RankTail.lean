import Orbit.RankBoxes

noncomputable section
open Finset
namespace Runner
namespace Trio

def remainder (h : ℕ) (x : ℝ) := if h=3 then 2/x else 1/x^2

lemma drop_step {x : ℝ} {h : ℕ} (hh : h=3 ∨ h=4) (hx : 0 < x) :
    2*(x+1)/(x+1)^h ≤ remainder h x - remainder h (x+1) := by
  rcases hh with rfl|rfl
  · norm_num [remainder]
    field_simp
    linarith
  norm_num [remainder]
  field_simp
  linarith

variable {S I : Finset ℕ} {v w n h : ℕ} {X Y : ℝ}

lemma full_shell (H : ValGap h S) (hs : PosSet S) (hv : v ∈ S)
    (hi : I ⊆ S) (hh : h=3 ∨ h=4) (hn : 0 < n)
    (hm : ∀ i ∈ I, rankHeight S v i = n+1) :
    ∑ i ∈ I, 1/(high v i:ℝ) ≤ remainder h n - remainder h ((n:ℝ)+1) := by
  refine le_trans ?_ (drop_step hh (Nat.cast_pos.mpr hn))
  calc
    _ ≤ ∑ _i ∈ I, 1/((n:ℝ)+1)^h := by
      refine sum_le_sum fun i g => one_div_le_one_div_of_le (by positivity) ?_
      have e := H.high_code hs hv (hi g)
      rw [hm _ g] at e
      exact_mod_cast e
    _ = I.card/((n:ℝ)+1)^h := by rw [sum_const,nsmul_eq_mul,mul_one_div]
    _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast edge_count hs hi hm)
      (by positivity)

lemma high_shells (H : ValGap h S) (hs : PosSet S) (hv : v ∈ S)
    (hi : I ⊆ S) (hh : h=3 ∨ h=4) (hn : 0 < n)
    (hm : ∀ i ∈ I, n < rankHeight S v i) :
    ∑ i ∈ I, 1/(high v i:ℝ) ≤ remainder h n := by
  let L := max n (I.sup (rankHeight S v))
  have hL : n ≤ L := le_max_left ..
  let f := fun i => rankHeight S v i - 1
  have hp (i) (g : i ∈ I) : f i ∈ Ico n L := by
    have hu : rankHeight S v i ≤ L := (le_sup (f:=rankHeight S v) g).trans (le_max_right ..)
    have := hm i g
    unfold f
    exact mem_Ico.mpr (by omega)
  rw [← sum_fiberwise_of_maps_to hp]
  let R := fun j : ℕ => -remainder h j
  have hc : ∑ i ∈ Ico n L, (R (i+1) - R i) ≤ remainder h n := by
    rw [sum_Ico_sub R hL]
    unfold R remainder
    split <;> linarith [show 0 ≤ 2/(L:ℝ) by positivity,show 0 ≤ 1/(L:ℝ)^2 by positivity]
  refine le_trans (sum_le_sum ?_) hc
  intro j hj
  have he (i) (g : i ∈ I.filter fun x => f x=j) : rankHeight S v i = j+1 := by
    obtain ⟨hu,he⟩ := mem_filter.mp g
    have := hm _ hu
    unfold f at he
    omega
  unfold R
  rw [neg_sub_neg,Nat.cast_add,Nat.cast_one]
  exact full_shell H hs hv ((filter_subset ..).trans hi) hh
    (lt_of_lt_of_le hn (mem_Ico.mp hj).1) he

lemma high_tail (H : ValGap h S) (hs : PosSet S) (hv : v ∈ S)
    (hh : h=3 ∨ h=4) (hn : 0 < n) (hy : 0 < Y) :
    ∑ i ∈ remote S v Y, 1/(high v i:ℝ) ≤ (n:ℝ)^2/Y + remainder h n := by
  let p := fun i => rankHeight S v i ≤ n
  have hr : remote S v Y ⊆ S := filter_subset ..
  rw [← sum_filter_add_sum_filter_not _ p]
  apply add_le_add
  · let A := (remote S v Y).filter p
    have h1 : A.card ≤ n^2 := square_count hs ((filter_subset ..).trans hr)
      (v:=v) fun _ g => (mem_filter.mp g).2
    refine le_trans (b:=∑ _i ∈ A, 1/Y) (sum_le_sum fun i hi =>
      one_div_le_one_div_of_le hy (mem_filter.mp (mem_filter.mp hi).1).2.le) ?_
    rw [sum_const,nsmul_eq_mul,mul_one_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast h1) hy.le
  exact high_shells H hs hv ((filter_subset ..).trans hr) hh hn
    fun _ g => lt_of_not_ge (mem_filter.mp g).2

lemma root_tail (H : ValGap 3 S) (hs : PosSet S) (hv : v ∈ S)
    (hx : 1 ≤ X) (hy : X^3 ≤ Y) :
    ∑ i ∈ remote S v Y, 1/(high v i:ℝ) ≤ 5/X := by
  have hx' := zero_lt_one.trans_le hx
  have hl : 0 < ⌊X⌋₊ := Nat.floor_pos.mpr hx
  have hu : (⌊X⌋₊:ℝ) ≤ X := Nat.floor_le hx'.le
  refine (high_tail H hs hv (.inl rfl) hl (lt_of_lt_of_le (by positivity) hy)).trans ?_
  have h1 : (⌊X⌋₊:ℝ)^2/Y ≤ 1/X := by
    rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hy) hx',one_mul]
    exact le_trans (by rw [pow_succ X];gcongr : (⌊X⌋₊:ℝ)^2 * X ≤ X^3) hy
  have h2 : 2/(⌊X⌋₊:ℝ) ≤ 4/X := by
    rw [div_le_div_iff₀ (by positivity) hx']
    linarith [Nat.lt_floor_add_one X,show (1:ℝ) ≤ ⌊X⌋₊ by exact_mod_cast hl]
  rw [remainder,if_pos rfl]
  exact (add_le_add h1 h2).trans_eq (by ring)

end Trio
end Runner
