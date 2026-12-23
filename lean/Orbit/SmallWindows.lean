import Orbit.Harmonic
import Orbit.Halfway

noncomputable section
open Finset
namespace Runner

/-- The phase lattice is only required on speeds actually present. -/
def Lattice (D : ℕ) (S : Finset ℕ) (c : ℕ → ℝ) :=
  ∀ v ∈ S, ∃ n : ℤ, (D:ℝ)*c v = n

variable {D v w : ℕ} {S T : Finset ℕ} {c : ℕ → ℝ}
  {k h t e a b : ℝ} {j : ℤ}

lemma zero_lattice (D : ℕ) (S : Finset ℕ) : Lattice D S 0 := fun _ _ => ⟨0,by simp⟩
lemma Lattice.on (hc : Lattice D S c) (ht : T ⊆ S) : Lattice D T c :=
  fun v hv => hc v (ht hv)

lemma Lattice.floorLabel (hc : Lattice D S c) (hd : 0 < D)
    (hv : v ∈ S) (hw : w ∈ S) (hj : 0 < label c v w j) :
    1 ≤ D * label c v w j := by
  obtain ⟨n,hn⟩ := hc v hv
  obtain ⟨m,hm⟩ := hc w hw
  let u : ℤ := D*j + red v w*m - red w v*n
  have g : (D:ℝ)*label c v w j = u := by
    unfold u label twist co
    push_cast
    linear_combination (red v w:ℝ)*hm - (red w v:ℝ)*hn
  have hu : 0 < u := by
    exact_mod_cast ((mul_pos (Nat.cast_pos.mpr hd) hj).trans_eq g : (0:ℝ) < u)
  rw [g];exact_mod_cast (show (1:ℤ) ≤ u by omega)

lemma integer_count {J : Finset ℤ} {l r : ℝ} (h : l ≤ r)
    (hx : ∀ i ∈ J, l ≤ i ∧ (i:ℝ) ≤ r) : (J.card:ℝ) ≤ r-l+1 := by
  rcases J.eq_empty_or_nonempty with h0|hn
  · rw [h0,card_empty,Nat.cast_zero];linarith
  obtain ⟨i,hi,hl⟩ := exists_min_image J id hn
  obtain ⟨j,hj,hr⟩ := exists_max_image J id hn
  have hs : J ⊆ Finset.Icc i j := fun t ht => mem_Icc.mpr ⟨hl _ ht,hr _ ht⟩
  refine (Nat.cast_le.mpr (card_le_card hs)).trans ?_
  have hg : i ≤ j := hl _ hj
  rw [Int.card_Icc,← Int.cast_natCast (R:=ℝ),Int.toNat_of_nonneg (by omega)]
  push_cast
  linarith [(hx i hi).1,(hx j hj).2]

def fired (k a b : ℝ) (c : ℕ → ℝ) (v w : ℕ) (t : ℝ) :=
  (bank k a c v w).filter fun j => t ∈ Set.Ioo (label c v w j * a) (label c v w j*b)

lemma pulse_eq (k a b : ℝ) (c : ℕ → ℝ) (v w : ℕ) (t : ℝ) :
    pulse k a b c v w t = ∑ j ∈ fired k a b c v w t, 1/label c v w j := by
  rw [pulse,fired,sum_filter]
  apply sum_congr rfl
  intro j _
  split
  · exact place_inside ‹_›
  exact place_outside ‹_›

lemma pulse_count (ha : 0 < a) (hab : a ≤ b) (ht : 0 < t)
    (k : ℝ) (c : ℕ → ℝ) (v w : ℕ) :
    ((fired k a b c v w t).card:ℝ) ≤ (b/a-1)*t/b+1 := by
  have hb := ha.trans_le hab
  have h : t/b-twist c v w ≤ t/a-twist c v w :=
    sub_le_sub (div_le_div_of_nonneg_left ht.le ha hab) le_rfl
  have h' : t/a-twist c v w-(t/b-twist c v w) = (b/a-1)*t/b := by field_simp;ring
  rw [← h']
  apply integer_count h
  intro i hi
  obtain ⟨l,u⟩ := (mem_filter.mp hi).2
  rw [← div_lt_iff₀ hb] at u
  rw [← lt_div_iff₀ ha] at l
  unfold label at u l
  constructor <;> linarith

lemma pulse_estimate {u : ℝ} (ha : 0 < a) (hab : a ≤ b) (ht : 0 < t) (hu : 0 ≤ u)
    (hl : ∀ j ∈ fired k a b c v w t, 1/label c v w j ≤ u) :
    pulse k a b c v w t ≤ (b/a-1)*t/b*u+u := by
  rw [pulse_eq]
  refine (sum_le_sum hl).trans ?_
  rw [sum_const,nsmul_eq_mul,← one_mul u,← add_one_mul]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right (pulse_count ha hab ht k c v w) hu

lemma pulse_basic (ha : 0 < a) (hab : a ≤ b) (ht : 0 < t)
    (k : ℝ) (c : ℕ → ℝ) (v w : ℕ) :
    pulse k a b c v w t ≤ b/a-1+b/t := by
  have hb := ha.trans_le hab
  have he : (b/a-1)*t/b*(b/t) = b/a-1 := by field_simp
  refine le_trans (pulse_estimate ha hab ht (by positivity : 0 ≤ b/t) ?_) (by rw [he])
  intro j hj
  obtain ⟨hi,_,h'⟩ := mem_filter.mp hj
  rw [div_le_div_iff₀ (bank_pos hi) ht]
  linarith only [h']

lemma Lattice.pulse_le (hc : Lattice D S c) (hd : 0 < D) (hv : v ∈ S) (hw : w ∈ S)
    (ha : 0 < a) (hab : a ≤ b) (ht : 0 < t) (k : ℝ) :
    pulse k a b c v w t ≤ b/a-1+D := by
  have hb := ha.trans_le hab
  rcases le_total (b/t) D with g|g
  · exact (pulse_basic ha hab ht ..).trans (by linarith)
  refine (pulse_estimate ha hab ht (Nat.cast_nonneg D) ?_).trans ?_
  · intro j hj
    have hp := bank_pos (mem_filter.mp hj).1
    exact (div_le_iff₀ hp).mpr (hc.floorLabel hd hv hw hp)
  have g' : 0 ≤ b/a-1 := sub_nonneg.mpr ((one_le_div ha).mpr hab)
  apply add_le_add _ le_rfl
  exact (mul_le_mul_of_nonneg_left g (by positivity : 0 ≤ (b/a-1)*t/b)).trans
    (le_of_eq (by field_simp))

end Runner
