import Orbit.RatioTriangle

noncomputable section
open Finset
namespace Runner
namespace Trio

abbrev Signal := ℝ → ℝ
def clock (n : ℕ) (f : Signal) : Signal := fun t => f (n*t)
def correlate (f g : Signal) := mean (fun t => f t * g t)
def alternative (f : Signal) := ∀ t, f t = 0 ∨ f t = 1

variable {f g : Signal} {x y u r : ℝ} {n : ℕ}

lemma correlate_symm (f g : Signal) : correlate f g = correlate g f := by
  simp only [correlate,mul_comm]

lemma shift_int (hp : Function.Periodic f 1) (x : ℝ) (n : ℤ) : f (x+n)=f x := by
  simpa using hp.int_mul n x

lemma clock_per (hp : Function.Periodic f 1) (n : ℕ) :
    Function.Periodic (clock n f) 1 := by
  intro x
  rw [clock,clock,mul_add,mul_one]
  simpa using hp.nat_mul n (n*x)

lemma Reads.whole (hf : Reads f x) (hp : Function.Periodic f 1) (n : ℕ) :
    avg 0 n f = n*x := by
  induction n with
  | zero => simp [avg]
  | succ n ih =>
    rw [Nat.cast_succ,← avg_join (Nat.cast_nonneg n)
      (show (n:ℝ) ≤ n+1 by linarith) (hf.ok.band ..) (hf.ok.band ..),ih]
    have ht : avg n (n+1) f = x :=
      (turn_period hp n).symm.trans hf.at_mean
    rw [ht];ring

lemma Reads.clock (hf : Reads f x) (hp : Function.Periodic f 1) (hn : 0 < n) :
    Reads (Trio.clock n f) x := by
  have h : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  refine ⟨hf.ok.comp (u:=fun t => n*t) (by fun_prop),?_⟩
  unfold mean Trio.clock
  rw [avg_dilate zero_le_one h,mul_zero,mul_one,hf.whole hp]
  field_simp

lemma mean_clock (hf : Tame f) (hp : Function.Periodic f 1) (hn : 0 < n) :
    mean (clock n f) = mean f := ((read hf).clock hp hn).at_mean

def pulseAt (n : ℕ) (u r : ℝ) : Signal :=
  fun x => bit (wrap (n*x-u) ≤ r)

lemma pulse_chi (n : ℕ) (u r : ℝ) :
    pulseAt n u r = clock n (chi (arc (u-r) (u+r))) := by
  funext x
  have e : wrap (n*x-u) ≤ r ↔ n*x ∈ arc (u-r) (u+r) := by
    constructor
    · intro h
      obtain ⟨a,b⟩ := abs_le.mp h
      exact ⟨round (n*x-u),by linarith,by linarith⟩
    rintro ⟨j,hl,hr⟩
    exact (wrap_le _ j).trans (abs_le.mpr ⟨by linarith,by linarith⟩)
  by_cases h : wrap (n*x-u) ≤ r
  · exact (bit_on h).trans (chi_pos (e.mp h)).symm
  exact (bit_off h).trans (chi_out (mt e.mpr h)).symm

lemma pulse_ok (n : ℕ) (u r : ℝ) : Tame (pulseAt n u r) := by
  rw [pulse_chi]
  exact (Tame.of_chi (arc_meas ..)).comp (u:=fun t => n*t) (by fun_prop)

lemma pulse_per (n : ℕ) (u r : ℝ) : Function.Periodic (pulseAt n u r) 1 := by
  rw [pulse_chi];exact clock_per (arc_per _ _) _

lemma pulse_upper (hn : 0 < n) (u : ℝ) (hr : 0 ≤ r) : mean (pulseAt n u r) ≤ 2*r := by
  rw [pulse_chi,mean_clock (Tame.of_chi (arc_meas ..)) (arc_per _ _) hn]
  exact (area_turn (arc_meas ..)).symm.trans_le (arc_ball _ _ hr)

end Trio
end Runner
