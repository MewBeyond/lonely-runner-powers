import Orbit.Calibrate

noncomputable section
open Finset
namespace Runner
open Mark

/-- One column of the quadratic certificate. -/
structure Column where
  p : ℤ
  s : ℤ
  A : ℤ
  B : ℤ
  D : ℤ
  H : ℤ
  R : ℤ
  S : ℤ
  T : ℤ
  U : ℤ
  V : ℤ
  cap : ℤ

def col₁ : Column := ⟨128028,188316,27432,97586,151073,189084,
  -54014,-54014,-38182,-84158,79368,6489000⟩
def col₂ : Column := ⟨128054,179750,27478,73817,154829,193867,
  -54027,-54027,-39937,-79875,84496,7041514⟩
def col₃ : Column := ⟨140800,108646,19758,21919,89962,246188,
  -26180,-60400,-22161,-44323,36943,9619100⟩

namespace Column
variable (q : Column)

def Q : Mark → Mark → ℝ
  | first, first | last, last => q.A
  | solo, solo => q.B
  | early, early | late, late => q.D
  | full, full => q.H
  | first, early | early, first | late, last | last, late => q.R
  | first, full | full, first | last, full | full, last => q.S
  | solo, early | early, solo | solo, late | late, solo => q.T
  | solo, full | full, solo | early, late | late, early => q.U
  | early, full | full, early | late, full | full, late => q.V
  | _, _ => 10000

def quad (x : Mark → ℝ) := ∑ i ∈ six, ∑ j ∈ six, q.Q i j * (x i * x j)
def lin (x : Mark → ℝ) := ∑ i ∈ six, q.Q i i * x i
def weight : ℝ := 2*q.p+(q.s:ℝ)

def form {K : Type*} [CommRing K] (a b c d e f : K) :=
  q.A*(a^2+c^2)+q.B*b^2+q.D*(d^2+e^2)+q.H*f^2+
   2*(10000*(a*b+a*c+b*c+a*e+c*d)+q.R*(a*d+c*e)+q.S*(a+c)*f+
      q.T*b*(d+e)+q.U*(b*f+d*e)+q.V*(d+e)*f)

def diag {K : Type*} [CommRing K] (a b c d e f : K) :=
  q.A*(a+c)+q.B*b+q.D*(d+e)+q.H*f

lemma form_eq (x : Mark → ℝ) :
    q.quad x = q.form (x first) (x solo) (x last) (x early) (x late) (x full) := by
  simp only [quad,sum_six,Q,form]
  ring

lemma diag_eq (x : Mark → ℝ) :
    q.lin x = q.diag (x first) (x solo) (x last) (x early) (x late) (x full) := by
  simp only [lin,sum_six,Q,diag]
  ring

lemma factorial_eq (x : Mark → ℝ) :
    ∑ i ∈ six, ∑ j ∈ six, q.Q i j * (x i * x j - bit (i=j)*x i) =
      q.quad x - q.lin x := by
  unfold quad lin
  simp only [mul_sub,sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single_of_mem i (in_six i),bit_on rfl,one_mul]
  intro j _ g
  rw [bit_off (Ne.symm g),zero_mul,mul_zero]

end Column
end Runner
