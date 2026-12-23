import Orbit.CubicTest

noncomputable section
open Finset
namespace Runner
namespace Trio

def level : ℝ := 13/6
def aim : ℝ := 9/25
def collision : ℝ := 1/14000
def dust : ℝ := 1/10000000

def plain (x y z : ℝ) :=
  5/6 - 5*z/6 - (x+y)/3 +
  (7*z^2/24 + z*(x+y)/3 + (x^2+y^2)/24) - x*y/6 -
  (z^3/24 + z^2*(x+y)/12 + z*(x^2+y^2)/24 + (x^3+y^3)/432)

def value (z : ℝ) :=
  5/6 - 5*z/6 + 7*z^2/24 - z^3/24 +
  2*aim*(-1/3+z/3-z^2/12) - (1+z)*aim^2/12 - aim^3/216

lemma level_pos : 0 < level := by norm_num [level]
lemma collision_pos : 0 < collision := by norm_num [collision]
lemma dust_pos : 0 < dust := by norm_num [dust]

lemma asymmetry (d z : ℝ) :
    plain (aim+d) (aim-d) z = value z + d^2*((3-z)/12-aim/72) := by
  unfold plain value
  ring

lemma slope (z : ℝ) : -z^2/8+(7/12-aim/3)*z-5/6+2*aim/3-aim^2/12 < 0 := by
  unfold aim
  linarith only [sq_nonneg (75*z-139)]

lemma value_anti : Antitone value := by
  intro u v h
  have h1 : value u - value v =
      (v-u)*(-(-((u+v)/2)^2/8+(7/12-aim/3)*((u+v)/2)-5/6+2*aim/3-aim^2/12)
        +(v-u)^2/96) := by unfold value;ring
  apply sub_nonneg.mp
  rw [h1]
  exact mul_nonneg (sub_nonneg.mpr h)
    (add_nonneg (neg_nonneg.mpr (slope _).le) (by positivity))

lemma plain_slack {x y z : ℝ} (ha : (x+y)/2 = aim)
    (hx : x+z ≤ level+collision) (hy : y+z ≤ level+collision) :
    4*collision+1/1000+50*dust < plain x y z := by
  have h : z ≤ level+collision-aim := by linarith
  have he : 0 ≤ (3-z)/12-aim/72 := by
    unfold aim level collision at *
    linarith
  calc
    _ < value (level+collision-aim) := by norm_num [value,aim,level,collision,dust]
    _ ≤ value z := value_anti h
    _ ≤ plain (aim+(x-y)/2) (aim-(x-y)/2) z := by
      rw [asymmetry]
      exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) he)
    _ = _ := by rw [← ha,show (x+y)/2+(x-y)/2=x by ring,show (x+y)/2-(x-y)/2=y by ring]

end Trio
end Runner
