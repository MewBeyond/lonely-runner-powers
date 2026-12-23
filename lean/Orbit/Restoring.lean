import Orbit.Selected

noncomputable section
open Finset
namespace Runner

variable {k h a b c d T H eps : ℝ} {S U : Finset ℕ}

lemma block_mono (hk : 0 < k) (hh : 0 < h) (hs : PosSet S) (sub : U ⊆ S) :
    blockTax k h U ≤ blockTax k h S := by
  unfold blockTax
  refine (sum_le_sum_of_subset_of_nonneg (f:=fun v => ∑ w ∈ U, paid k h v w) sub
    (fun v hv _ => sum_nonneg fun w hw => paid_nn hk hh (hs v hv) (hs w (sub hw)))).trans ?_
  exact sum_le_sum fun v hv => sum_le_sum_of_subset_of_nonneg sub
    fun w hw _ => paid_nn hk hh (hs v hv) (hs w hw)

lemma weight_pairs (k h c : ℝ) (U : Finset ℕ) :
    (∑ v ∈ U, ∑ w ∈ U, if levy k h v w ≤ c^2 then edgeWt true (v,w) else 0) =
      weighted (links k h c U) := by
  rw [weighted,links,sum_filter,sum_product]

lemma loss_sum (hk : 0 < k) (hh : 0 < h) (hc : 0 < c) (hd : 0 < d)
    (hs : PosSet U) (hl : ∀ v ∈ U, d ≤ cap h v) :
    d^2 * U.card^2 ≤ d^2 * weighted (links k h c U) +
      2*k^2*(∑ v ∈ U, ∑ w ∈ U, leak k h v w) + 2*k^2/c^2 * blockTax k h U := by
  have g := sum_le_sum (s:=U) fun v hv => sum_le_sum (s:=U) fun w hw =>
    lost_pair hk hh hc hd (hs v hv) (hs w hw) (hl v hv) (hl w hw)
  simp only [sum_const,nsmul_eq_mul,sum_add_distrib,← mul_sum,weight_pairs] at g
  rw [sum_comm (f:=fun v w => leak k h w v)] at g
  unfold blockTax
  linarith only [g]

lemma Gauge.restore (G : Gauge a b c T H eps) (M : Midway k h S) :
    (1/2-a)^2 * ((middle h a b S).card:ℝ)^2 ≤
      (1/2-a)^2 * weighted (selected k h a b c S) +
        2*k^2*leaks k h S + 2*k^2/c^2 * blockTax k h S := by
  have h : middle h a b S ⊆ S := filter_subset ..
  refine (loss_sum M.kpos M.width G.c0 G.dpos (fun v hv => M.pos v (h hv))
    (fun _ hv => (mem_filter.mp hv).2.1)).trans ?_
  exact add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (leak_middle M G.b1 a) (by positivity)))
      (mul_le_mul_of_nonneg_left (block_mono M.kpos M.width M.pos h) (by positivity))

def delta : ℝ := 1/4000000
def overhead (a c e l r : ℝ) :=
  2/(1/2-a)^2 * ((e^2/8 + 45/4*(delta-l) + 17/16*l) / cutFactor e) +
  r*(2/((1/2-a)*c)^2+8)
def midWeight (k h a b c : ℝ) (S : Finset ℕ) := weighted (selected k h a b c S) / k^2

variable {e l r u : ℝ}

lemma normalized_restore {m W L q : ℝ} (hk : 0 < k) (hd : 0 < d) (hc : 0 < c)
    (h : d^2*m^2 ≤ d^2*W + 2*k^2*L + 2*k^2/c^2*q) :
    (m/k)^2 ≤ W/k^2 + (2/d^2*L + q*(2/(d*c)^2)) := by
  field_simp at h ⊢
  linarith

lemma cut_positive (he : 0 < e) (hu : e ≤ 1/12) : 0 < cutFactor e :=
  div_pos (mul_pos he (by linarith)) (by norm_num)

lemma Gauge.estimate (G : Gauge a b c T H eps) (M : Midway k h S)
    (hu : 1/2 ≤ u) (hu' : u ≤ 1) (hp : margin k S u ≤ delta)
    (hl : l ≤ blockTax k h S) (hr : blockTax k h S ≤ r)
    (he : 0 < e) (he' : e ≤ 1/12) :
    (midFrac k h a b S)^2 ≤ midWeight k h a b c S + overhead a c e l r := by
  have q := M.sieve hu hu' he he'
  have d := G.dpos
  have g := normalized_restore M.kpos d G.c0 (G.restore M)
  refine g.trans (add_le_add le_rfl (add_le_add ?_ ?_))
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [le_div_iff₀ (cut_positive he he')]
    linarith only [q,hp,hl]
  have hn := block_nn M.kpos M.width M.pos
  exact mul_le_mul hr (le_add_of_nonneg_right (by norm_num)) (by positivity) (hn.trans hr)
end Runner
