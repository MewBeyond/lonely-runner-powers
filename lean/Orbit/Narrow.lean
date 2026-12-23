import Orbit.WidthIneq

noncomputable section
open Finset
namespace Runner

def edgeScale (e K z : ℝ) := max ((1+e)*K*z) (1+e*K)

lemma edge_scale_bound {x e K z : ℝ} (hx : 1 ≤ x) (h : x ≤ K)
    (he : 0 ≤ e) (he' : e < 1) (hz : 0 ≤ z) (hz' : 1 ≤ K*z^9) :
    gain x ^ 4 * ((1 + e*(K/x))/(1-e)) ≤ edgeScale e K z / (1-e) := by
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (ninth_end hx h he hz hz') (by linarith)

lemma narrow_bound {S T : Finset ℕ} {E : Links} {n e K z : ℝ}
    (hs : PosSet S) (ht : PosSet T) (h : E ⊆ S ×ˢ T)
    (hn : (S.card:ℝ) ≤ n) (hn' : (T.card:ℝ) ≤ n)
    (he : 0 ≤ e) (he' : e < 1) (hk : 0 < K)
    (hz : 0 ≤ z) (hz' : 1 ≤ K*z^9) (b : inBox e K K E) :
    (72/100 * weighted E)^4 ≤ n^6 * (edgeScale e K z / (1-e))^2 := by
  have hw : 0 ≤ weighted E := sum_nonneg fun _ _ =>
    mul_nonneg (mask_range _).1 (mask_range _).1
  rcases hw.eq_or_lt with hw0|hw0
  · rw [← hw0,mul_zero,zero_pow (by decide : (4:ℕ) ≠ 0)]
    positivity
  obtain ⟨R,f,g,x,y,H⟩ := extract h hs ht (thin:=true) hw0
  have a := co_pos H.fp g
  have d := co_pos H.gp f
  have h1 := H.to_rect H.sub b
  have h2 := h1.norm_thin (H.sub.trans h) hs ht H.fp H.gp H.xl H.yr he he'
    (by positivity) (by positivity)
  obtain ⟨r,s⟩ := h1.sides (H.edges hw0) (H.sub.trans h) hs ht H.fp H.gp
  rw [le_div_iff₀ a,one_mul] at r
  rw [le_div_iff₀ d,one_mul] at s
  have ht1 := edge_scale_bound (co_ge H.fp _) r he he' hz hz'
  have ht2 := edge_scale_bound (co_ge H.gp _) s he he' hz hz'
  have ht0 := H.kept_four hn hn'
  simp only [factor,if_true,one_pow,mul_one] at ht0
  refine ht0.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine (mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ gain (thickness f g)^4)).trans ?_
  have hpos : 0 < 1-e := by linarith
  rw [thickness_eq]
  unfold gain
  rw [Real.mul_rpow a.le d.le,mul_pow,mul_mul_mul_comm, sq]
  have h4 : 0 ≤ edgeScale e K z := by unfold edgeScale; positivity
  unfold gain at ht1 ht2
  exact mul_le_mul ht1 ht2 (by positivity) (by positivity)

end Runner
