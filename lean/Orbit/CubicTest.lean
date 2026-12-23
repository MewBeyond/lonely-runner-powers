import Orbit.Residues

noncomputable section
open Finset
namespace Runner
namespace Trio

def fallTwo (x : ℝ) := x*(x-1)
def fallThree (x : ℝ) := x*(x-1)*(x-2)

def test (x y z : ℝ) :=
  -(z-1)*(z-4)*(z-5)/24 - (z-1)*(z-4)*(x+y)/12 +
  (1-z)*(fallTwo x+fallTwo y)/24 - (fallThree x+fallThree y)/432 - x*y/6

def blank (x y z : ℝ) := (bit (x+z=0)+bit (y+z=0))/2

lemma blank_nn (x y z : ℝ) : 0 ≤ blank x y z :=
  div_nonneg (add_nonneg (bit_nn _) (bit_nn _)) (by norm_num)

lemma two_nn (x : ℕ) : 0 ≤ fallTwo x := by
  rcases x.eq_zero_or_pos with h|h
  · simp [h,fallTwo]
  exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (by exact_mod_cast h))

lemma three_nn (x : ℕ) : 0 ≤ fallThree x := by
  by_cases h : x < 2
  · interval_cases x <;> norm_num [fallThree]
  exact mul_nonneg (two_nn x) (sub_nonneg.mpr (by exact_mod_cast le_of_not_gt h))

lemma consec (n j : ℕ) : 0 ≤ ((n:ℝ)-j)*((n:ℝ)-(j+1)) := by
  rcases le_or_gt n j with h|h
  · have H : (n:ℝ) ≤ j := by exact_mod_cast h
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  have H : (j:ℝ)+1 ≤ n := by exact_mod_cast h
  exact mul_nonneg (by linarith) (by linarith)

lemma at_two (x y : ℕ) : test x y 2 ≤ 0 := by
  have h := consec (x+y) 2
  push_cast at h
  unfold test fallTwo
  linarith only [h,three_nn x,three_nn y,mul_nonneg (Nat.cast_nonneg (α:=ℝ) x) (Nat.cast_nonneg y)]

lemma at_three (x y : ℕ) : test x y 3 ≤ 0 := by
  have h := consec (x+y) 1
  push_cast at h
  unfold test fallTwo
  linarith only [h,three_nn x,three_nn y]

lemma other (x y z : ℕ) (h : z=1 ∨ 4 ≤ z) : test x y z ≤ 0 := by
  have a : (1:ℝ) ≤ z := by exact_mod_cast (show 1 ≤ z by omega)
  have b : 0 ≤ ((z:ℝ)-1)*(z-4) := by
    rcases h with h|h
    · simp [h]
    have : (4:ℝ) ≤ z := by exact_mod_cast h
    exact mul_nonneg (by linarith) (by linarith)
  have c := consec z 4
  push_cast at c
  unfold test
  have d := mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr a)
    (neg_nonpos.mpr (add_nonneg (two_nn x) (two_nn y)))
  linarith only [d,three_nn x,three_nn y,
    mul_nonneg b (add_nonneg (Nat.cast_nonneg (α:=ℝ) x) (Nat.cast_nonneg y)),
    mul_nonneg (sub_nonneg.mpr a) c,
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) x) (Nat.cast_nonneg y)]

lemma test_symm (x y z : ℝ) : test x y z = test y x z := by unfold test;ring

lemma drops (x y : ℕ) : test (x+1) y 0 ≤ test x y 0 := by
  unfold test fallTwo fallThree
  linarith only [sq_nonneg (2*(x:ℝ)-13),Nat.cast_nonneg (α:=ℝ) y]

lemma lower_arg (x y : ℕ) : test x y 0 ≤ test ((min x 1 : ℕ):ℝ) y 0 := by
  induction x with
  | zero => exact le_rfl
  | succ x g =>
    rw [Nat.cast_succ,min_eq_right (Nat.succ_pos _)]
    by_cases h : x=0
    · simp [h]
    rw [min_eq_right (Nat.pos_of_ne_zero h)] at g
    exact (drops x y).trans g

lemma at_zero (x y : ℕ) : test x y 0 ≤ blank x y 0 := by
  refine (lower_arg x y).trans ?_
  rw [test_symm]
  refine (lower_arg y (min x 1)).trans ?_
  by_cases hx : x=0
  · by_cases hy : y=0
    · norm_num [test,fallTwo,fallThree,blank,bit,hx,hy]
    rw [min_eq_right (Nat.pos_of_ne_zero hy)]
    norm_num [test,fallTwo,fallThree,blank,bit,hx,hy]
  rw [min_eq_right (a:=x) (Nat.pos_of_ne_zero hx)]
  by_cases hy : y=0
  · norm_num [test,fallTwo,fallThree,blank,bit,hx,hy]
  rw [min_eq_right (Nat.pos_of_ne_zero hy)]
  norm_num [test,fallTwo,fallThree,blank,bit,hx,hy]

theorem minorant (x y z : ℕ) : test x y z ≤ blank x y z := by
  by_cases hz : z=0
  · rw [hz,Nat.cast_zero];exact at_zero ..
  refine le_trans ?_ (blank_nn ..)
  by_cases h : z=2
  · rw [h,Nat.cast_ofNat];exact at_two ..
  by_cases g : z=3
  · rw [g,Nat.cast_ofNat];exact at_three ..
  exact other x y z (by omega)

end Trio
end Runner
