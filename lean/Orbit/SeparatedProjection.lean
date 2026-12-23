import Orbit.GraphGrowth
import Orbit.Radius

noncomputable section
open Finset
namespace Runner
namespace Graphs
open scoped Pointwise

def Avoids (F : Finset ℤ) (n : ℕ) (r : ℝ) :=
  ∀ d ∈ F, ∀ k : ℤ, |r*d-n*k| < 1 → d = 0

lemma scalar_projection {F : Finset ℤ} {n : ℕ} (he : n = 4*F.card) (hn : 0 < n) :
    ∃ r, Avoids F n r := by
  let I := (F.erase 0).image Int.natAbs
  have hi : PosSet I := by
    intro x hx
    obtain ⟨i,g,rfl⟩ := mem_image.mp hx
    exact Int.natAbs_pos.mpr (mem_erase.mp g).1
  have hcard : I.card ≤ F.card := card_image_le.trans (card_erase_le ..)
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hm : 2 * (I.card:ℝ) < (n:ℝ) := by exact_mod_cast (by omega : 2*I.card < n)
  have hs : 0 < survival n I 0 2 := lt_of_lt_of_le
    (by rw [sub_pos,div_lt_iff₀ hp,one_mul];exact hm)
    (trivial_survival hi hp (by norm_num) _)
  obtain ⟨x,_,hx⟩ := surv_witness hs
  refine ⟨(n:ℝ)*x,fun d hd k e => ?_⟩
  by_contra h
  have hg := hx d.natAbs (mem_image_of_mem Int.natAbs (mem_erase.mpr ⟨h,hd⟩))
  simp only [distV,Pi.zero_apply,sub_zero] at hg
  have hh (m : ℤ) : 1 < (n:ℝ)*|d.natAbs*x - m| := by
    linarith only [hg,mul_le_mul_of_nonneg_left (wrap_le (d.natAbs*x) m) hp.le]
  rw [mul_right_comm,mul_assoc,← mul_sub,abs_mul,abs_of_pos hp] at e
  rcases le_total (0:ℤ) d with hv|hv
  · have he' := hh k
    rw [Int.cast_natAbs,abs_of_nonneg hv] at he'
    exact he'.not_ge e.le
  have he' := hh (-k)
  rw [Int.cast_natAbs,abs_of_nonpos hv,Int.cast_neg,Int.cast_neg,neg_mul,neg_sub_neg,abs_sub_comm] at he'
  exact he'.not_ge e.le

def pin (r : ℝ) (x : ℤ) : ℤ := ⌊r*x⌋
def hue (r : ℝ) (x : ℤ) : ℕ := ⌊6*(r*x-pin r x)⌋₊
lemma pin_error (r : ℝ) (x : ℤ) :
    0 ≤ r*x-pin r x ∧ r*x-pin r x < 1 := by
  rw [pin]
  exact ⟨sub_nonneg.mpr (Int.floor_le _), by linarith [Int.lt_floor_add_one (r*x)]⟩
lemma hue_mem (r : ℝ) (x : ℤ) : hue r x ∈ range 6 := by
  obtain ⟨h₁,h₂⟩ := pin_error r x
  rw [hue,mem_range,Nat.floor_lt (by positivity)]
  push_cast;linarith

end Graphs
end Runner
