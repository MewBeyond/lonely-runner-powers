import Orbit.Neighborhood

noncomputable section
open Finset
namespace Runner
namespace Trio
open Hue
namespace World

variable {A : World} {i j d L : ℕ} {s x : ℝ}

lemma scaled_local (hi : i ∈ A.S) (hd : 0 < d) (hL : 0 < L) (hm : d ∣ L*i)
    (s : ℝ) (b : Bool) :
    Local ((L*i/d:ℕ):ℝ) (fun x => A.view s b i (L*x/d)) := by
  have h : 0 < L*i := Nat.mul_pos hL (A.speeds _ hi)
  have h' := Nat.div_pos (Nat.le_of_dvd h hm) hd
  have he : (fun x => A.view s b i (L*x/d)) =
      pulseAt (L*i/d) (A.phase s b i) A.width := by
    funext t
    have e : ((L*i/d:ℕ):ℝ)*d=L*(i:ℝ) := by exact_mod_cast Nat.div_mul_cancel hm
    have ht : i*(L*t/d) = ((L*i/d:ℕ):ℝ)*t := by
      field_simp
      linarith only [congrArg (· * t) e]
    simp only [view,pulseAt,ht]
  rw [he]
  exact pulse_local h' _ _

lemma clear_near (hi : i ∈ A.S) (hj : j ∈ A.near i) :
    i ∣ A.L*j ∧ A.L*j/i ≤ A.B*A.L := by
  obtain ⟨hu,hb⟩ := near_iff.mp hj
  obtain ⟨w,hw⟩ := A.clear i hi j hu hb
  have hp : 0 < red i j := red_pos (A.speeds i hi) _
  have he : A.L*j = i*(red j i*w) := by
    rw [hw,mul_right_comm,red_cross]
    ring
  rw [he,Nat.mul_div_cancel_left _ (A.speeds _ hi)]
  refine ⟨dvd_mul_right ..,Nat.mul_le_mul ((le_max_right ..).trans hb) ?_⟩
  rw [hw]
  exact Nat.le_mul_of_pos_left w hp

lemma mark_clocked (hi : i ∈ A.S) (s : ℝ) (a : Hue) :
    Clocked i (2*(A.B:ℝ)^3*A.L) (clock A.L (A.marked s i a)) := by
  let F := fun t : ℝ => A.L*t/i
  have g := (mark_listens hi s a).adapt F
  have h (p) (hp : p ∈ tests (A.near i)) :
      Local ((A.B:ℝ)*A.L) (fun x => A.viewVec s p (F x)) := by
    have hj : p.1 ∈ A.near i := (mem_product.mp hp).1
    obtain ⟨hu,hv⟩ := clear_near hi hj
    exact (scaled_local (near_iff.mp hj).1 (A.speeds _ hi) A.Lpos hu s p.2).looser
      (by exact_mod_cast hv)
  have h1 := Local.compose (I:=tests (A.near i))
    (A:=fun _ => (A.B:ℝ)*A.L) (G:=fun p x => A.viewVec s p (F x))
    h (fun _ => bit_cases _) g
  have hc : ∑ _p ∈ tests (A.near i), (A.B:ℝ)*A.L ≤ 2*(A.B:ℝ)^3*A.L := by
    rw [sum_const,nsmul_eq_mul,tests,card_product,card_univ,Fintype.card_bool]
    push_cast
    have hu : ((A.near i).card:ℝ) ≤ (A.B:ℝ)^2 := A.neighborhood hi
    linarith only [mul_le_mul_of_nonneg_right hu (mul_nonneg A.B_pos.le A.L_pos.le)]
  refine ⟨_,h1.looser hc,?_⟩
  have hx := A.speeds _ hi
  funext t
  change A.marked s i a (A.L*t) = A.marked s i a (A.L*(i*t)/i)
  rw [show A.L*(i*t)/i=A.L*t by field_simp]

end World
end Trio
end Runner
