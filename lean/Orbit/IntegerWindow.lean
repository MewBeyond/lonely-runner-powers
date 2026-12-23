import Orbit.PairInversion

noncomputable section
open Finset
namespace Runner
def window (x y : ℝ) := (Ioc ⌊x⌋ ⌊y⌋).erase (0:ℤ)
def positiveWindow (a b : ℤ) := Icc 1 b.toNat \ Icc 1 a.toNat

variable {x y W : ℝ} {n : ℤ} {a b : ℤ}

lemma mem_window : n ∈ window x y ↔ n ≠ 0 ∧ x < (n:ℝ) ∧ (n:ℝ) ≤ y := by
  simp only [window,mem_erase,mem_Ioc,Int.floor_lt,Int.le_floor]

lemma window_error (h : x ≤ y) : |((window x y).card:ℝ) - (y-x)| ≤ 2 := by
  have he : ((Ioc ⌊x⌋ ⌊y⌋).card:ℝ) = (⌊y⌋:ℝ) - ⌊x⌋ := by
    rw [Int.card_Ioc]
    exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr (Int.floor_mono h))
  unfold window
  by_cases g : (0:ℤ) ∈ Ioc ⌊x⌋ ⌊y⌋
  · have e := card_erase_add_one g
    have ee : (((Ioc ⌊x⌋ ⌊y⌋).erase (0:ℤ)).card:ℝ)+1 = ((Ioc ⌊x⌋ ⌊y⌋).card:ℝ) :=
      by exact_mod_cast e
    rw [abs_le]
    constructor <;> linarith [Int.floor_le x, Int.floor_le y,
      Int.lt_floor_add_one x, Int.lt_floor_add_one y]
  rw [erase_eq_of_notMem g,he,abs_le]
  constructor <;> linarith [Int.floor_le x, Int.floor_le y,
    Int.lt_floor_add_one x, Int.lt_floor_add_one y]

lemma mem_positiveWindow {i : ℕ} :
    i ∈ positiveWindow a b ↔ 0 < i ∧ a < (i:ℤ) ∧ (i:ℤ) ≤ b := by
  simp only [positiveWindow,mem_sdiff,mem_Icc]
  omega

lemma window_split (f : ℤ → ℝ) (x y : ℝ) :
    ∑ n ∈ window x y, f n =
      ∑ i ∈ positiveWindow ⌊x⌋ ⌊y⌋, f i +
      ∑ i ∈ positiveWindow (-⌊y⌋-1) (-⌊x⌋-1), f (-(i:ℤ)) := by
  rw [← sum_filter_add_sum_filter_not (window x y) (0 < ·)]
  congr 1
  · symm
    refine sum_bij' (fun i _ => (i:ℤ)) (fun z _ => z.toNat) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
    all_goals
      intro i hi
      have hi' := hi
      simp only [window,mem_erase,mem_Ioc,mem_filter,mem_positiveWindow] at hi' ⊢
      omega
  symm
  refine sum_bij' (fun i _ => -(i:ℤ)) (fun z _ => (-z).toNat) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  all_goals
    intro i hi
    have hi' := hi
    simp only [window,mem_erase,mem_Ioc,mem_filter,mem_positiveWindow] at hi' ⊢
    omega

lemma window_caps (hw : 0 ≤ W) (hx : -W ≤ x) (hy : y ≤ W) :
    (⌊y⌋.toNat:ℝ) ≤ W ∧ ((-⌊x⌋-1).toNat:ℝ) ≤ W := by
  have g (a : ℤ) (ha : (a:ℝ) ≤ W) : (a.toNat:ℝ) ≤ W := by
    have e : (a.toNat:ℝ) = max (a:ℝ) 0 := by exact_mod_cast Int.ofNat_toNat a
    rw [e]
    exact max_le ha hw
  exact ⟨g _ ((Int.floor_le _).trans hy),g _ (by push_cast;linarith [Int.lt_floor_add_one x])⟩

lemma window_card (hw : 0 ≤ W) (hx : -W ≤ x) (hy : y ≤ W) :
    ((window x y).card:ℝ) ≤ 2*W := by
  have h (a b : ℤ) : ((positiveWindow a b).card:ℝ) ≤ b.toNat := by
    apply Nat.cast_le.mpr
    simpa [Nat.card_Icc] using card_le_card
      (show positiveWindow a b ⊆ Icc 1 b.toNat from sdiff_subset)
  have he := window_split (fun _ => 1) x y
  simp only [sum_const,nsmul_eq_mul,mul_one] at he
  rw [he,two_mul]
  obtain ⟨ha,hb⟩ := window_caps hw hx hy
  exact add_le_add ((h ..).trans ha) ((h ..).trans hb)

end Runner
