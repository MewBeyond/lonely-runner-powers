import Orbit.Coloring

noncomputable section
open Finset
namespace Runner

def fog : ℝ := 1/10000000000

def sharpColor (k : ℝ) (j : ℕ) := 3*k < 2^j ∨ j = 232

variable {k h : ℝ} {j : ℕ} {S : Finset ℕ}

lemma far_empty (hs : PosSet S) (hj : 3*k < 2^j) : far k j S = ∅ := by
  apply eq_empty_of_forall_notMem
  rintro ⟨u,v⟩ hv
  obtain ⟨hp,_,g⟩ := mem_filter.mp hv
  have hh := (co_ge (hs v (mem_product.mp hp).2) u).trans g
  rw [le_div_iff₀ (by positivity),one_mul] at hh
  exact hj.not_ge hh

lemma far_graph (hk : 0 < k) (hs : PosSet S) (hn : (S.card:ℝ) ≤ k) (j : ℕ) :
    ((far k j S).card:ℝ)^4 ≤ (2^22)^4 * k^6 * (3*k*(3*k/2^j)) := by
  refine rect_bound hs hs (filter_subset ..) hn hn (by positivity) (by positivity) ?_
  intro e he
  obtain ⟨hp,h1,h2⟩ := mem_filter.mp he
  simp only [sub_self,zero_mul]
  obtain ⟨hu,hv⟩ := mem_product.mp hp
  exact ⟨(co_pos (hs _ hu) _).le,h1,(co_pos (hs _ hv) _).le,h2⟩

lemma far_232 (hk : 0 < k) (hs : PosSet S) (hn : (S.card:ℝ) ≤ k) :
    2*(far k 232 S).card ≤ (64/5:ℝ)*k^2*fog := by
  have h1 : (2*(((2:ℝ)^22)) )^4 * 9 / 2^232 ≤ (64/5*fog)^4 := by
    unfold fog;norm_num
  have h2 := mul_le_mul_of_nonneg_right h1 (pow_nonneg hk.le 8)
  apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by unfold fog;positivity)
  linarith only [h2,far_graph hk hs hn 232]

lemma sharp_30 (h : k < 2^28) : sharpColor k 30 :=
  .inl (by linarith)

lemma Midway.flat_error (M : Midway k h S) (hj : sharpColor k j) :
    2*(far k j (solid h S)).card ≤ (64/5:ℝ)*k^2*fog := by
  have hs : PosSet (solid h S) := fun v hv => M.pos v (mem_filter.mp hv).1
  rcases hj with g|rfl
  · rw [far_empty hs g,card_empty,Nat.cast_zero,mul_zero]
    unfold fog;positivity
  refine far_232 M.kpos hs ?_
  rw [← M.num]; exact_mod_cast (card_filter_le S (fun v => cap h v = 1))

lemma Midway.flat_bound (M : Midway k h S) (hj : sharpColor k j) :
    (plateau k h S)^2 ≤ (64/5)*(j+1)*(blockTax k h (solid h S)+fog) := by
  have hk := M.kpos
  rw [plateau,div_pow,div_le_iff₀ (by positivity)]
  linarith only [M.color_count j,mul_le_mul_of_nonneg_left (M.flat_error hj)
    (by positivity : 0 ≤ (j:ℝ)+1)]
end Runner
