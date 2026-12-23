import Orbit.ReversingPairs

/-! Work at one place of the X cover. The pointwise test in a chart
is used before taking any mean over places. -/

noncomputable section
open Finset
namespace Runner
namespace Twelve

def start (A : Cover p) (t : A.K) (j : Fin 6) : A.K :=
  if j.val < 3 then t else -t

/-- Index the four roots by t, it, -t, -it. At each root there are
three cube roots. Pair equal indices for adjacent fourth roots. The
upper budget g is the mean gain, including the finite correction. -/
def LowFibre (p B C : ℕ) (g : ℝ) :=
  ∃ (D : Coeff p) (t : D.cover.K) (x y : Fin 6 → ℝ),
    t^4 = -(B:D.cover.K)/(C:D.cover.K) ∧
    (∀ j, ∃ (M : Mark D.cover (start D.cover t j))
            (N : Mark D.cover (D.cover.i*start D.cover t j)),
      D.zeroWeight M (x j) ∧ D.zeroWeight N (y j)) ∧
    (∑ j, (x j+y j))/12 ≤ g

variable {p A B C : ℕ}

lemma sixth (x y : Fin 6 → ℝ) {g : ℝ} (h : (∑ j, (x j+y j))/12 ≤ g) :
    ∃ j, (x j+y j)/2 ≤ g := by
  by_contra! bad
  have e := sum_lt_sum_of_nonempty (univ_nonempty (α := Fin 6))
    (f:=fun _ => 2*g) (g:=fun j => x j+y j) (fun j _ => by linarith [bad j])
  norm_num at e
  linarith

lemma LowFibre.test (h : SumData A B C) {g : ℝ} (hg : LowFibre p B C g) :
    Test p (ord p A) (ord p (A*(B*C))) g := by
  obtain ⟨D,t,x,y,ht,mark,v⟩ := hg
  obtain ⟨j,hj⟩ := sixth x y v
  obtain ⟨M,N,hm,hn⟩ := mark j
  have e : (start D.cover t j)^4 = -(B:D.cover.K)/(C:D.cover.K) := by
    unfold start
    split
    · exact ht
    · rwa [show (-t)^4 = t^4 by ring]
  exact fromPair h e M N hm hn hj

end Twelve
end Runner
