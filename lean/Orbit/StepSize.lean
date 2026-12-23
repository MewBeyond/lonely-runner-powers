import Orbit.PrimitiveSample
import Orbit.SetProgression

noncomputable section
open Finset
namespace Runner
namespace Graphs

variable {b g X y i j J : ℕ} {d : ℤ}

lemma shrink_step (hg : 0 < g) (h : g*y=g*X+(i-j)*b) :
    y = X + (i-j)/red g b * red b g := by
  have hg' := red_pos hg b
  have e : red g b*y = red g b*X+(i-j)*red b g := by
    apply Nat.mul_right_cancel (Nat.gcd_pos_of_pos_left b hg)
    rw [add_mul, mul_right_comm (red g b) y, mul_right_comm (red g b) X,
      mul_assoc (i-j),red_mul,red_mul']
    exact h
  have hd : red g b ∣ i-j :=
    (red_cop hg b).dvd_of_dvd_mul_right
      ((Nat.dvd_add_right (Nat.dvd_mul_right (red g b) X)).mp (by rw [← e]; exact dvd_mul_right ..))
  apply Nat.eq_of_mul_eq_mul_left hg'
  rw [mul_add,← mul_assoc (red g b),Nat.mul_div_cancel' hd]
  exact e

def castSet (S : Finset ℕ) : Finset ℤ := S.image (fun v : ℕ => (v:ℤ))

lemma cast_size (S : Finset ℕ) : (castSet S).card=S.card :=
  card_image_of_injective S Nat.cast_injective

lemma hit_iff {S : Finset ℕ} :
    i ∈ inAP (castSet S) J b d ↔
    i < J ∧ ∃ v ∈ S, (v:ℤ) = d+i*b := by
  simp only [inAP,mem_filter,mem_range,castSet,mem_image]

lemma difference (hj : j ≤ i) (hj' : (↑(g*X):ℤ)=d+j*b) (hi : (↑(g*y):ℤ)=d+i*b) :
    g*y=g*X+(i-j)*b := by
  have e : (↑(g*y):ℤ)=↑(g*X)+↑(i-j)*b := by
    rw [hi,hj',Nat.cast_sub hj,sub_mul]
    ring
  exact_mod_cast e

end Graphs
end Runner
