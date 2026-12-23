import Orbit.PrimeLocal

noncomputable section
open Finset
namespace Runner

variable {p : ℕ}

lemma budget_few (h : p ∈ small) : Budget (discount p) (damp p) (waste p) := by
  have hp := (small_mem.mp h).1
  obtain ⟨cap,-,a,b,atTest,atLarge,-⟩ := tests p h
  have hn : (0:ℝ) < testN p := by exact_mod_cast a
  have ht : (testN p:ℝ) ≤ 130000 := by exact_mod_cast b
  unfold discount waste
  rw [if_pos h,if_pos h]
  have v := damp_small h
  refine ⟨basic_nn p,damp_nn p,damp_lt hp,tUp p,by unfold tUp; positivity,
    by unfold tUp; linarith,?_,?_,fun u hu hu' _ => pow_le_pow_left₀ hu hu' _⟩
  · have k := gate_check hp.one_lt cap (by decide) atLarge
    rw [show ((710000:ℕ):ℝ)/1000000 = 71/100 by norm_num] at k
    exact (cross_mono v.1 v.2).trans_lt k
  · exact (cross_mono v.1 v.2).trans_lt
      (gate_check hp.one_lt cap (by omega) atTest)

lemma cross_far {r : ℝ} (hr : 0 ≤ r) (hs : r ≤ 1/4) :
    crossing 1 r ≤ (256/255)^2 * r^4 ∧ crossing 1 r ≤ 256/255^2 := by
  have h := pow_le_pow_left₀ hr hs 4
  have he : (1-r^4)⁻¹ ≤ 256/255 := by
    rw [inv_eq_one_div, div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hm : crossing 1 r ≤ (256/255)^2 * r^4 := by
    unfold crossing
    rw [one_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀
      (inv_nonneg.mpr (by linarith)) he _) (pow_nonneg hr _)
  exact ⟨hm,hm.trans (by linarith only [h])⟩

lemma far_cube {u r : ℝ} (hu : 0 ≤ u) (hr : 0 ≤ r)
    (hu' : u ≤ 73/1000) (hg : gateF u ≤ (256/255)^2 * r^4) :
    u ^ 3 ≤ 156/100 * r ^ 6 := by
  let c : ℝ := (256/255)^2 * (1073/1000)^3 / (927/1000)
  have h0 : u^2 ≤ c * r^4 := by
    rw [gateF,div_le_iff₀ (by positivity)] at hg
    have h1 := mul_le_mul_of_nonneg_left (show (927:ℝ)/1000 ≤ 1-u by linarith)
      (sq_nonneg u)
    have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity : 0 ≤ 1+u)
      (by linarith : 1+u ≤ 1073/1000) 3) (by positivity : 0 ≤ (256/255)^2 * r^4)
    unfold c
    linarith only [h1,h2,hg]
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity)
  have hx := pow_le_pow_left₀ (sq_nonneg u) h0 3
  have hy : c^3 ≤ (156/100:ℝ)^2 := by norm_num [c]
  rw [mul_pow,← pow_mul,← pow_mul] at hx
  rw [mul_pow,← pow_mul,← pow_mul]
  exact hx.trans (mul_le_mul_of_nonneg_right hy (pow_nonneg hr 12))

lemma budget_far (hp : p.Prime) (h : p ∉ small) :
    Budget 1 (damp p) (waste p) := by
  have h1 : 512 < p := lt_of_not_ge fun he => h (small_mem.mpr ⟨hp,he⟩)
  have h2 : damp p ≤ 1/4 := by
    have h3 : (512:ℝ) ≤ p := by exact_mod_cast h1.le
    have h4 : (512:ℝ)^4 ≤ (p:ℝ)^4 := pow_le_pow_left₀ (by norm_num) h3 _
    apply le_of_pow_le_pow_left₀ (by decide : (2*9:ℕ) ≠ 0) (by norm_num)
    apply le_of_mul_le_mul_left _ (pow_pos (show (0:ℝ) < p by linarith) 4)
    rw [pow_mul,damp18 hp.pos]
    linarith
  have r := cross_far (damp_nn p) h2
  refine ⟨zero_le_one,damp_nn p,damp_lt hp,73/1000,by norm_num,by norm_num,
    r.2.trans_lt (by norm_num [gateF]),r.2.trans_lt (by norm_num [gateF]),?_⟩
  intro u hu hu' hg
  rw [waste,if_neg h,← damp6]
  exact far_cube hu (damp_nn p) hu' (hg.trans r.1)

lemma budget_all (hp : p.Prime) : Budget (discount p) (damp p) (waste p) := by
  by_cases h : p ∈ small
  · exact budget_few h
  rw [discount, if_neg h]
  exact budget_far hp h

end Runner
