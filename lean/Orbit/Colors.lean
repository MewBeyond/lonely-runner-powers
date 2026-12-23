import Orbit.CubicSlack

noncomputable section
open Finset
namespace Runner
namespace Trio

inductive Hue where
  | one | two | both
  deriving DecidableEq
open Hue

def palette : Finset Hue := {one,two,both}
lemma in_palette (a : Hue) : a ∈ palette := by cases a <;> simp [palette]

lemma sum_palette {α : Type*} [AddCommMonoid α] (f : Hue → α) :
    ∑ i ∈ palette, f i = f one + (f two + f both) := by simp [palette]

abbrev Vec := Hue → ℝ
abbrev Pair := Hue → Hue → ℝ
abbrev Cube := Hue → Hue → Hue → ℝ

def factor₂ (x : Vec) (a b : Hue) : ℝ := x a * (x b-bit (a=b))
def factor₃ (x : Vec) (a b c : Hue) : ℝ :=
  factor₂ x a b * (x c-bit (a=c)-bit (b=c))
def square (x : Vec) (a b : Hue) := x a * x b
def cube (x : Vec) (a b c : Hue) := x a * x b * x c

def prize : Hue → Hue → ℝ
  | both,both => 7/24
  | both,_ | _,both => 1/6
  | one,one | two,two => 1/24
  | _,_ => 0

lemma prize_bounds (a b : Hue) : 0 ≤ prize a b ∧ prize a b ≤ 7/24 := by
  cases a <;> cases b <;> norm_num [prize]

def base (x : Vec) := 5/6 - 5*x both/6 - (x one + x two)/3
def bonus (y : Pair) := ∑ a ∈ palette, ∑ b ∈ palette, prize a b * y a b
def penalty (y : Pair) (z : Cube) :=
  y one two/6 + z both both both/24 + (z both both one+z both both two)/12 +
  (z both one one + z both two two)/24 + (z one one one + z two two two)/432

lemma bonus_eq (y : Pair) :
    bonus y = y both both * (7/24) +
      (y both one+y both two+y one both+y two both)/6 + (y one one+y two two)/24 := by
  simp only [bonus,sum_palette,prize]
  ring

lemma ordinary (x : Vec) :
    base x + bonus (square x) - penalty (square x) (cube x) =
      plain (x one) (x two) (x both) := by
  rw [bonus_eq]
  unfold base plain square penalty cube
  ring

lemma factorial (x : Vec) :
    base x + bonus (factor₂ x) - penalty (factor₂ x) (factor₃ x) =
      test (x one) (x two) (x both) := by
  rw [bonus_eq]
  simp [base,penalty,factor₃,factor₂,bit,test,fallTwo,fallThree]
  ring

lemma penalty_le {y Y : Pair} {z Z : Cube}
    (hy : ∀ a b, y a b ≤ Y a b+dust)
    (hz : ∀ a b c, z a b c ≤ Z a b c+dust) :
    penalty y z ≤ penalty Y Z + dust := by
  unfold penalty
  linarith only [dust_pos,hy one two,hz both both both,hz both both one,
    hz both both two,hz both one one,hz both two two,hz one one one,hz two two two]

lemma bonus_le {Y y : Pair} (hy : ∀ a b, Y a b ≤ y a b + dust) :
    bonus Y ≤ bonus y + 2*dust := by
  rw [bonus_eq,bonus_eq]
  linarith only [dust_pos,hy both both,hy both one,hy both two,hy one both,
    hy two both,hy one one,hy two two]

end Trio
end Runner
