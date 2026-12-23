import Orbit.PrimePowers

noncomputable section
open Finset
namespace Runner

variable {p : ℕ}

lemma price_good (h : p ∈ small) : 1 ≤ cUp p ∧
    (1 + damp p ^2)/(1-damp p ^2) < cUp p ^2 := by
  obtain ⟨-,-,-,-,-,-,h₁,h₂,-⟩ := tests p h
  have hv : 0 < (100000000:ℝ)-(upN p:ℝ) := sub_pos.mpr (by exact_mod_cast (tests p h).1)
  have e : (100000000+(upN p:ℝ))*10000^2 < (100000000-(upN p:ℝ))*(costN p:ℝ)^2 := by
    have m := (Nat.cast_lt (α:=ℝ)).mpr h₂
    push_cast [Nat.cast_sub (tests p h).1.le] at m
    norm_num
    exact m
  have a := damp_small h
  constructor
  · unfold cUp
    rw [le_div_iff₀ (by norm_num),one_mul]
    exact_mod_cast h₁
  refine lt_of_le_of_lt (show (1 + damp p ^2)/(1-damp p ^2) ≤ (1+vUp p)/(1-vUp p) from
    div_le_div₀ (by linarith [a.1,sq_nonneg (damp p)]) (by linarith [a.1])
      (sub_pos.mpr a.2) (by linarith [a.1])) ?_
  rw [div_lt_iff₀ (sub_pos.mpr a.2)]
  unfold vUp cUp
  linarith only [e]

lemma cross_mono {B r v : ℝ} (hv : r^2 ≤ v) (hu : v < 1) :
    crossing B r ≤ B^4 * v^2 / (1-v^2)^2 := by
  have a := pow_le_pow_left₀ (sq_nonneg _) hv 2
  rw [← pow_mul] at a
  have b := pow_lt_one₀ ((sq_nonneg _).trans hv) hu (by decide : (2:ℕ) ≠ 0)
  unfold crossing
  rw [mul_pow,inv_pow,← div_eq_mul_inv]
  exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left a (by positivity))
    (by have := sub_pos.mpr b; positivity)
    (pow_le_pow_left₀ (sub_nonneg.mpr b.le) (sub_le_sub_left a _) _)

lemma gate_check {p v t : ℕ} (hp : 1 < p) (hv : v < 100000000)
    (ht : t ≤ 1000000) (he : Ntest p v t) :
    basic p ^4 * ((v:ℝ)/100000000)^2 / (1-((v:ℝ)/100000000)^2)^2 <
      gateF ((t:ℝ)/1000000) := by
  have h : ((p-17:ℕ):ℝ)^4 * (v:ℝ)^2 * 100000000^2 * (1000000+(t:ℝ))^3 <
      (t:ℝ)^2 * (1000000-(t:ℝ)) * ((p-1:ℕ):ℝ)^4 * (100000000^2-(v:ℝ)^2)^2 := by
    have m := (Nat.cast_lt (α:=ℝ)).mpr he
    push_cast [Nat.cast_sub ht, Nat.cast_sub (Nat.pow_le_pow_left hv.le 2)] at m
    norm_num
    exact m
  have pv : (0:ℝ) < ((p-1:ℕ):ℝ) := by exact_mod_cast show 0 < p-1 by omega
  have v0 : (v:ℝ)/100000000 < 1 := by rw [div_lt_iff₀ (by norm_num),one_mul]; exact_mod_cast hv
  have v1 := sub_pos.mpr (pow_lt_one₀ (by positivity) v0 (by decide : (2:ℕ) ≠ 0))
  unfold basic gateF
  have v2 : 0 < (100000000:ℝ)^2 - (v:ℝ)^2 := by linarith only [v1]
  field_simp
  linarith only [h]

end Runner
