import Orbit.Tile

noncomputable section
open Finset
namespace Runner
namespace Tile
variable {I : Tile} {k M : ℝ} {v : ℕ} {x : ℝ}

lemma fits.len_le (h : I.fits k M v) :
    I.len ≤ M/(k*v) := by
  have e : M/(k*v) = M/(2*k*v) - -M/(2*k*v) := by
    rw [mul_assoc (2:ℝ)]
    ring
  rw [e,len]
  exact sub_le_sub h.2 h.1

lemma fits.either (h : I.fits k M v) (hx : I.l ≤ x ∧ x ≤ I.r) :
    |x| ≤ M/(2*k*v) := by
  rw [abs_le,← neg_div]
  exact ⟨h.1.trans hx.1,hx.2.trans h.2⟩

lemma fits.small (_h : I.fits k M v) (hv : 0 < v)
    (hm : 0 < M) (hk : 32*M ≤ k) :
    M/(2*k*v) ≤ 1/64 := by
  have hv' : (1:ℝ) ≤ v := by exact_mod_cast hv
  have hp : 0 < k := by linarith
  rw [div_le_iff₀ (by positivity)]
  linarith only [hk,le_mul_of_one_le_right hp.le hv']

lemma fits.short (h : I.fits k M v) (hv : 0 < v)
    (hm : 0 < M) (hk : 32*M ≤ k) : I.len ≤ 1 := by
  have h1 := h.small hv hm hk
  obtain ⟨hl,hr⟩ := h
  rw [neg_div] at hl
  unfold len
  linarith

lemma fits.abs (h : I.fits k M v) (hv : 0 < v)
    (hm : 0 < M) (hk : 32*M ≤ k) (hx : I.l ≤ x ∧ x ≤ I.r) : |x| ≤ 1/64 :=
  (h.either hx).trans (h.small hv hm hk)

lemma fits.endpoints (h : I.fits k M v) :
    |I.l| ≤ M/(2*k*v) ∧ |I.r| ≤ M/(2*k*v) :=
  ⟨h.either ⟨le_rfl,I.ord⟩,h.either ⟨I.ord,le_rfl⟩⟩

lemma shift_unique {i j : ℤ} (h : I.len ≤ 1)
    (hi : x-i ∈ I.line) (hj : x-j ∈ I.line) : i = j := by
  unfold len at h
  obtain ⟨li,ri⟩ := Set.mem_Ico.mp hi
  obtain ⟨lj,rj⟩ := Set.mem_Ico.mp hj
  have hl : (i:ℝ) < j+1 := by linarith
  have hr : (j:ℝ) < i+1 := by linarith
  have h1 : i < j+1 := by exact_mod_cast hl
  have h2 : j < i+1 := by exact_mod_cast hr
  omega
end Tile

def site (v n : ℕ) := (n:ℝ)/v

lemma site_unit {v n : ℕ} (h : n ∈ range v) : site v n ∈ Set.Ico (0:ℝ) 1 :=
  ⟨by unfold site;positivity,
    (div_lt_one (show (0:ℝ) < v from Nat.cast_pos.mpr ((Nat.zero_le _).trans_lt (mem_range.mp h)))).mpr
      (by exact_mod_cast mem_range.mp h)⟩

end Runner
