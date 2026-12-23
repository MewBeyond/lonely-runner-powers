import Orbit.LowQuartic

noncomputable section
open Finset
namespace Runner
namespace Trio
open Twelve Slot

variable {S : Finset ℕ} {u : Cell} {q : Row} {U : ℕ}

lemma Wide.reduce (h : ValGap 4 S) (hs : PosSet S) (hu : u ∈ project S) :
    Wide (lowered u) := by
  have g := project_pos hs hu
  intro p a b
  rw [at_lowered,at_lowered,order_div (gcd₃_dvd ..),order_div (gcd₃_dvd ..)]
  have he := h.sep (mem_project.mp hu a) (mem_project.mp hu b) p
  have ha := g.le_order p a
  have hb := g.le_order p b
  omega

lemma weighted_shape (hu : Positive u) (h : dot u q = 0) :
    Adds (coeffTimes (lowered u) (abs₃ q)) := by
  have he : dot (lowered u) q = 0 := by
    apply mul_left_cancel₀ (show (gcd₃ u:ℤ) ≠ 0 by exact_mod_cast hu.gcd.ne')
    rw [mul_zero]
    have hh := h
    rw [← scale_lowered u] at hh
    simp only [dot,dir,scale₃,Nat.cast_mul] at hh ⊢
    linear_combination hh
  rw [dot,dir] at he
  have hh := abs_add he
  simp only [Int.natAbs_mul,Int.natAbs_natCast] at hh
  simpa only [coeffTimes,abs₃,mul_comm] using hh

theorem quartic_explicit (hO : O) (hs : PosSet S) (h : ValGap 4 S)
    (hu : u ∈ project S) (hq : q ∈ listed u U) :
    (span₃ u:ℝ) < bp 90 * (U:ℝ)^46 := by
  obtain ⟨he,hf,hg⟩ := mem_listed.mp hq
  have ha := project_pos hs hu
  have hc : Positive (abs₃ q) :=
    fun i => by rw [at_abs];exact Int.natAbs_pos.mpr (full_iff.mp hf i)
  rw [ha.span]
  exact quartic_top hO ha.lower hc ha.reduce (Wide.reduce h hs hu) (weighted_shape ha hg) he

theorem quartic_arithmetic (hO : O) (hs : PosSet S) (h : ValGap 4 S) : HeightBound S := by
  intro u hu q U hq
  exact (quartic_explicit hO hs h hu hq).le

end Trio
end Runner
