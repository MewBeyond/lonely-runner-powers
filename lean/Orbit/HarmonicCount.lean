import Orbit.Envelope

noncomputable section
open Finset
namespace Runner
namespace Trio

variable {ι : Type*} [Zero ι] [DecidableEq ι]

def returns (I : Finset ι) (D : ι → ℤ) :=
  (I.erase 0).filter (fun q => D q = 0)

lemma mem_returns {q : ι} {I : Finset ι} {D : ι → ℤ} :
    q ∈ returns I D ↔ q ≠ 0 ∧ q ∈ I ∧ D q = 0 := by
  rw [returns,mem_filter,mem_erase,and_assoc]

lemma count_harmonics {F : Signal} (hf : ∀ t, 0 ≤ F t) {I : Finset ι} (hz : 0 ∈ I)
    (a : ι → ℂ) (D : ι → ℤ) (hd : D 0 = 0)
    (h : ∀ t : ℝ, (F t:ℂ) = ∑ q ∈ I, a q * spin (D q) t)
    {r : ℝ} (hr : ∀ q ∈ I, ‖a q‖ ≤ r) :
    mean F ≤ ‖a 0‖ + (returns I D).card * r := by
  have he : (mean F:ℂ) = ∑ q ∈ I, if D q = 0 then a q else 0 := by
    rw [mean_cast]
    simp_rw [h]
    rw [cmean_sum (f:=fun q t => a q * spin (D q) t)
      (fun q _ => (spin_int (D q)).const_mul _)]
    simp_rw [scaled_ortho]
  have hg : mean F = ‖(mean F:ℂ)‖ := by
    have hn : 0 ≤ mean F := MeasureTheory.integral_nonneg hf
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hn]
  rw [hg,he,← add_sum_erase _ _ hz,if_pos hd,← sum_filter]
  refine (norm_add_le ..).trans (add_le_add_left ((norm_sum_le ..).trans ?_) _)
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun _ hq => hr _ (mem_returns.mp hq).2.1

abbrev Row₂ := ℤ × ℤ
abbrev Row := ℤ × ℤ × ℤ

def duoBox (N : ℕ) : Finset Row₂ := band N ×ˢ band N
def box (N : ℕ) : Finset Row := band N ×ˢ duoBox N

def pairDir (i j : ℕ) (q : Row₂) : ℤ := q.1*i + q.2*j
def dir (i j l : ℕ) (q : Row) : ℤ := q.1*i + q.2.1*j + q.2.2*l

def twoRows (K i j : ℕ) := returns (duoBox K) (pairDir i j)
def allRows (K i j l : ℕ) := returns (box K) (dir i j l)
def full (q : Row) : Prop := q.1 ≠ 0 ∧ q.2.1 ≠ 0 ∧ q.2.2 ≠ 0
instance (q : Row) : Decidable (full q) := by unfold full;infer_instance
def rows (K i j l : ℕ) := (allRows K i j l).filter full

lemma duo_zero (N : ℕ) : 0 ∈ duoBox N := mem_product.mpr ⟨zero_mem_band _,zero_mem_band _⟩
lemma box_zero (N : ℕ) : 0 ∈ box N := mem_product.mpr ⟨zero_mem_band _,duo_zero _⟩

lemma dir_zero (i j l : ℕ) : dir i j l 0 = 0 := by simp [dir]
lemma pairDir_zero (i j : ℕ) : pairDir i j 0 = 0 := by simp [pairDir]

lemma full_ne {q : Row} (h : full q) : q ≠ 0 := by
  rintro rfl
  exact h.1 rfl

lemma rows_iff {q : Row} {K i j l : ℕ} :
    q ∈ rows K i j l ↔ q ∈ box K ∧ full q ∧ dir i j l q = 0 := by
  rw [rows,mem_filter,allRows,mem_returns]
  exact ⟨fun h => ⟨h.1.2.1,h.2,h.1.2.2⟩,fun h => ⟨⟨full_ne h.2.1,h.1,h.2.2⟩,h.2.1⟩⟩

end Trio
end Runner
