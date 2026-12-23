import Orbit.Gauge

noncomputable section
open Finset
namespace Runner

def links (k h c : ℝ) (U : Finset ℕ) :=
  (U ×ˢ U).filter (fun p => levy k h p.1 p.2 ≤ c^2)
def selected (k h a b c : ℝ) (S : Finset ℕ) := links k h c (middle h a b S)

variable {k h a b c d T H eps : ℝ} {S U : Finset ℕ} {v w : ℕ}

lemma Gauge.ratio_box (G : Gauge a b c T H eps) (M : Midway k h S) :
    inBox eps (H*k) (H*k) (selected k h a b c S) := by
  rintro ⟨v,w⟩ he
  obtain ⟨hp,ht⟩ := mem_filter.mp he
  obtain ⟨hv,hw⟩ := mem_product.mp hp
  obtain ⟨hv,lv,uv⟩ := mem_filter.mp hv
  obtain ⟨hw,lw,uw⟩ := mem_filter.mp hw
  have p := G.c_interval M.kpos M.width (M.pos v hv) (M.pos w hw) lv uv lw uw ht
  have t : levy k h w v ≤ c^2 := by rw [levy_swap];exact ht
  exact ⟨p.1,p.2,G.c_interval M.kpos M.width (M.pos w hw) (M.pos v hv) lw uw lv uv t⟩

lemma mask_diag (hv : 0 < v) : mask (red v v) = 1 := by
  simp [red,Nat.div_self hv,mask]

lemma leak_row (hk : 0 < k) (hh : 0 < h) (hS : PosSet S) (hv : v ∈ S) (hs : U ⊆ S) :
    ∑ w ∈ U, leak k h v w ≤ ∑ w ∈ S.erase v, leak k h v w := by
  have e : leak k h v v = 0 := by rw [leak,mask_diag (hS v hv)];ring
  refine (sum_le_sum_of_subset_of_nonneg hs (f:=leak k h v)
    (fun w _ _ => leak_nn hk hh v w)).trans ?_
  rw [← add_sum_erase S _ hv,e,zero_add]

lemma leak_middle (M : Midway k h S) (hb : b < 1/2) (a : ℝ) :
    ∑ v ∈ middle h a b S, ∑ w ∈ middle h a b S, leak k h v w ≤ leaks k h S := by
  have hs : middle h a b S ⊆ flexible h S := by
    intro v hv
    obtain ⟨hv,-,he⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨hv,by linarith⟩
  refine (sum_le_sum (s:=middle h a b S) (fun v hv => leak_row M.kpos M.width M.pos
    (mem_filter.mp hv).1 (show middle h a b S ⊆ S from filter_subset ..))).trans ?_
  exact sum_le_sum_of_subset_of_nonneg hs fun _ _ _ =>
    sum_nonneg fun _ _ => leak_nn M.kpos M.width ..

lemma lost_pair (hk : 0 < k) (hh : 0 < h) (hc : 0 < c) (hd : 0 < d)
    (hv : 0 < v) (hw : 0 < w) (hl : d ≤ cap h v) (hr : d ≤ cap h w) :
    d^2 ≤ d^2*(if levy k h v w ≤ c^2 then edgeWt true (v,w) else 0) +
      k^2 * (leak k h v w+leak k h w v) + 2*k^2/c^2 * paid k h v w := by
  have h0 := paid_nn hk hh hv hw
  have hp : d^2 ≤ cap h v * cap h w := by rw [sq];exact mul_le_mul hl hr hd.le (hd.le.trans hl)
  split
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    let x := mask (red v w)
    let y := mask (red w v)
    have a := mask_range (red v w)
    have b := mask_range (red w v)
    have he : 1-x*y ≤ (1-x)+(1-y) := by
      unfold x y
      nlinarith [a.2,b.2]
    change d^2 ≤ d^2*(x*y) + _
    have hh := mul_le_mul_of_nonneg_left he (sq_nonneg d)
    have h1 := mul_le_mul_of_nonneg_right hp (show 0 ≤ (1-x)+(1-y) by unfold x y;linarith)
    unfold leak pace
    unfold x y at *
    field_simp
    linarith only [hh,h1]
  next hn =>
    have h1 := leak_nn hk hh v w
    have h2 := leak_nn hk hh w v
    refine le_add_of_nonneg_of_le (by positivity) ?_
    refine hp.trans ?_
    rw [paid,load_formula]
    have ha := mul_pos (cap_pos hh hv) (cap_pos hh hw)
    field_simp
    linarith [mul_le_mul_of_nonneg_left (le_of_not_ge hn) ha.le]

end Runner
