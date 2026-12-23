import Orbit.BandChange
import Orbit.Transport
import Orbit.PrimeTypical
import Orbit.ShortCover

noncomputable section
open Finset
namespace Runner
open MeasureTheory
variable {R k μ : ℝ} {D L N b : ℕ} {S : Finset ℕ} {c : ℕ → ℝ}

/-- Integrate a periodic indicator over a whole number of turns. -/
lemma area_long {s : Set ℝ} (hs : MeasurableSet s)
    (ht : Function.Periodic (chi s) 1) (L : ℕ) :
    avg 0 L (chi s) = L*area s := by
  induction L with
  | zero => simp [avg]
  | succ L ih =>
    rw [Nat.cast_succ,← avg_join (Nat.cast_nonneg L)
      (show (L:ℝ) ≤ L+1 by linarith) (Band.chi' _ _ hs) (Band.chi' _ _ hs),ih,
      avg_chi _ _ hs,← area_interval hs ht]
    ring

lemma area_stretch {s : Set ℝ} (hs : MeasurableSet s)
    (ht : Function.Periodic (chi s) 1) (hL : 0 < L) :
    area {t : ℝ | L*t ∈ s} = area s := by
  have hL' : (0:ℝ) < L := by exact_mod_cast hL
  change volume.real (Set.Ioo (0:ℝ) 1 ∩ ((fun t : ℝ => L*t) ⁻¹' s)) = _
  have h : Measurable (fun t : ℝ => L*t) := by fun_prop
  rw [← avg_chi _ _ (hs.preimage h)]
  change avg 0 1 (fun t => chi s (L*t)) = _
  rw [avg_dilate zero_le_one hL',mul_zero,mul_one,area_long hs ht]
  field_simp

def hits (k : ℝ) (S : Finset ℕ) (c : ℕ → ℝ) (μ : ℝ) := (good k S c μ)ᶜ

lemma mem_hits {t : ℝ} : t ∈ hits k S c μ ↔ ∃ v ∈ S, distV k c v t ≤ μ := by
  simp [hits,good]

lemma hits_stretch (k : ℝ) (S : Finset ℕ) (c : ℕ → ℝ) (μ : ℝ) (hL : 0 < L) :
    area {t : ℝ | L*t ∈ hits k S c μ} = area (hits k S c μ) := by
  refine area_stretch (good_meas ..).compl ?_ hL
  intro t
  have e : t+1 ∈ hits k S c μ ↔ t ∈ hits k S c μ := by
    simp only [mem_hits,show (1:ℝ) = ↑(1:ℤ) from Int.cast_one.symm,distV_per]
  by_cases h : t ∈ hits k S c μ
  · rw [chi_pos h,chi_pos (e.mpr h)]
  rw [chi_out h,chi_out (mt e.mp h)]

def corridor (N : ℕ) (R : ℝ) (S : Finset ℕ) :=
  ⋃ i ∈ S, arc ((i:ℝ)/N-R/N) ((i:ℝ)/N+R/N)

lemma corridor_upper (hN : 0 < N) (hR : 0 ≤ R) (S : Finset ℕ) :
    area (corridor N R S) ≤ S.card*(2*R/N) := by
  rw [mul_div_assoc,← nsmul_eq_mul,← sum_const]
  exact (area_biUnion ..).trans (sum_le_sum fun _ _ => arc_ball _ _ (by positivity))

lemma corridor_mem {n : ℤ} {t : ℝ} {i : ℕ} (hN : 0 < N) (hi : i ∈ S)
    (h : ∃ m : ℤ, n = (i:ℤ)+N*m) (he : |N*t-n| ≤ R) : t ∈ corridor N R S := by
  obtain ⟨m,rfl⟩ := h
  obtain ⟨hl,hr⟩ := abs_le.mp he
  push_cast at hl hr
  exact Set.mem_iUnion₂.mpr ⟨i,hi,m,by field_simp;linarith,by field_simp;linarith⟩

end Runner
