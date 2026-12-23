import Orbit.Regimes

noncomputable section
open Finset
namespace Runner

variable {a b c d i j g : ℕ}

lemma high_swap (a b : ℕ) : high a b = high b a := max_comm ..
lemma high_same (ha : 0 < a) : high a a = 1 := by
  simp [high,red,Nat.div_self ha]

lemma red_minimal (ha : 0 < a) (hb : 0 < b) (h : a*j=b*i) : red a b ∣ i := by
  have h1 : red a b*j = red b a*i := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.gcd_pos_of_pos_left _ ha)
    rw [mul_right_comm _ j,mul_right_comm _ i,red_mul,red_mul',h]
  have : 0 < red b a := red_pos hb _
  exact (red_cop ha b).dvd_of_dvd_mul_left (h1 ▸ dvd_mul_right (red a b) j)

lemma red_tri (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    red a c ≤ red a b * red b c := by
  refine Nat.le_of_dvd (Nat.mul_pos (red_pos ha _) (red_pos hb _))
    (red_minimal (j:=red c b*red b a) ha hc ?_)
  calc
    _ = (red b a*a)*red c b := by ring
    _ = (red a b*b)*red c b := by rw [red_cross]
    _ = (red c b*b)*red a b := by ring
    _ = _ := by rw [red_cross];ring

lemma high_tri (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    high a c ≤ high a b * high b c := by
  apply max_le
  · exact (red_tri ha hb hc).trans (Nat.mul_le_mul (le_max_left ..) (le_max_left ..))
  rw [mul_comm]
  exact (red_tri hc hb ha).trans (Nat.mul_le_mul (le_max_right ..) (le_max_right ..))

lemma high_gcd (ha : 0 < a) (b : ℕ) : high a (a.gcd b) ≤ high a b := by
  have h1 := Nat.gcd_pos_of_pos_left b ha
  have he := Nat.gcd_eq_right (Nat.gcd_dvd_left a b)
  rw [high,red,he,red,Nat.gcd_comm (a.gcd b) a,he,Nat.div_self h1]
  exact max_le (le_max_left ..) (high_pos ha b)

lemma high_through_gcd (ha : 0 < a) (hc : 0 < c) (b : ℕ) :
    high a c ≤ high a b * high (a.gcd b) c :=
  (high_tri ha (Nat.gcd_pos_of_pos_left b ha) hc).trans
    (Nat.mul_le_mul_right _ (high_gcd ha b))

end Runner
