import Orbit.ShortTotal

noncomputable section
open Finset
namespace Runner

def stretch : ℝ := 200001/200000
def maxArea : ℝ := 1-(908/1000)^2/2-1/16000

variable {D : ℕ} {S : Finset ℕ} {c : ℕ → ℝ}
  {k h Z μ e M q p r F : ℝ}

lemma stretch_one : 1 < stretch := by norm_num [stretch]
lemma stretch_pos : 0 < stretch := zero_lt_one.trans stretch_one

lemma short_normalize (hμ : 0 < μ)
    (H : ((1/μ)^2-(1/(μ*stretch))^2)/2*
        (1-p-r*(1/(1/(μ*stretch))-1/(1/μ))) ≤
      (1/μ)^2*q + ((1/μ/(1/(μ*stretch))-1+16*(1/μ)/Z)*(F^2/2)+D*e/2)) :
    (1-1/stretch^2)/2*(1-p-μ*r*(stretch-1)) ≤
      q+((stretch-1)+16*(1/μ)/Z)*((μ*F)^2/2)+μ^2*D*e/2 := by
  have hs := stretch_pos
  simp only [one_div_one_div] at H
  have g : 1/μ/(1/(μ*stretch)) = stretch := by field_simp
  rw [g] at H
  convert mul_le_mul_of_nonneg_left H (sq_nonneg μ) using 1
  · field_simp
  field_simp
  ring

lemma short_budget (hZ : 10^14 ≤ Z) (hμ : 9/10 ≤ μ)
    (hr : μ*r ≤ 1508/1000) (hp : p ≤ maxArea)
    (hF : 0 ≤ F) (hq : μ*F ≤ 908/1000) (he : μ^2*D*e ≤ 1/10^12)
    (H : (1-1/stretch^2)/2*(1-p-μ*r*(stretch-1)) ≤
      q+((stretch-1)+16*(1/μ)/Z)*((μ*F)^2/2)+μ^2*D*e/2) :
    2/10000000000 < q := by
  have hp' : 0 < μ := by linarith
  have hZ' : 0 < Z := by linarith
  have h2 : 16*(1/μ)/Z ≤ 1/10^12 := by
    rw [div_le_div_iff₀ hZ' (by positivity)]
    have := one_div_le_one_div_of_le (by norm_num) hμ
    linarith
  have h3 := pow_le_pow_left₀ (mul_nonneg hp'.le hF) hq 2
  have h4 := mul_le_mul (add_le_add (le_refl (stretch-1)) h2)
    (div_le_div_of_nonneg_right h3 (by norm_num : (0:ℝ) ≤ 2))
    (by positivity) (by unfold stretch;norm_num)
  unfold maxArea at hp
  unfold stretch at H h4
  linarith only [hr,hp,he,H,h4]

theorem short_cover (hc : Lattice D S c) (hd : 0 < D) (hS : PosSet S)
    (hh : 0 < h) (hZ : 10^14 ≤ Z) (hμ : 9/10 ≤ μ) (hk : μ*stretch ≤ k)
    (hr : μ*S.card/k ≤ 1508/1000) (hf : Few k Z e S)
    (he : μ^2*D*e ≤ 1/10^12)
    (hq : μ * flow k h S ≤ 908/1000)
    (hp : area (cores k h S c (1/μ)) ≤ maxArea) :
    2/10000000000 < survival k S c μ := by
  have hμ' : 0 < μ := by linarith
  have hs := stretch_pos
  have hk' := (mul_pos hμ' hs).trans_le hk
  have h1 := one_div_le_one_div_of_le (mul_pos hμ' hs) hk
  have hab := one_div_le_one_div_of_le hμ'
    (le_mul_of_one_le_right hμ'.le stretch_one.le)
  have g := short_cover_avg hc hd hS hk' hh h1 hab (by linarith : 0 < Z) hf
  rw [mul_div_right_comm (S.card:ℝ)] at g
  rw [mul_div_assoc] at hr
  have g2 := short_normalize hμ' g
  rw [one_div_one_div] at g2
  exact short_budget hZ hμ hr hp (flow_nn hk' hh S) hq he g2

end Runner
