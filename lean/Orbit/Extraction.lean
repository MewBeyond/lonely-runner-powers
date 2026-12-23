import Orbit.Inflation

/-! The two anchors factor both directed reduced ratios on the retained
edges. The fourth-power estimates later use this exact factorization. -/

noncomputable section
open Finset
namespace Runner

def edgeNorm (E : Finset (ℕ × ℕ)) (x y : ℕ → ℝ) :=
  ∑ e ∈ E, wt (x e.1) * wt (y e.2)

structure Located (R : Finset (ℕ × ℕ)) (f g : ℕ) : Prop where
  fp : 0 < f
  gp : 0 < g
  first : ∀ e ∈ R, red e.1 e.2 = red f g * (red e.1 f * red g e.2)
  second : ∀ e ∈ R, red e.2 e.1 = red g f * (red e.2 g * red f e.1)

structure Extracted (thin : Bool) (E : Finset (ℕ × ℕ)) (S T : Finset ℕ)
    (R : Finset (ℕ × ℕ)) (f g : ℕ) (x y : ℕ → ℝ) : Prop extends Located R f g where
  sub : R ⊆ E
  xl : x ∈ simplex S
  yr : y ∈ simplex T
  kept : (72/100) * ∑ e ∈ E, edgeWt thin e ≤ wt S.card * wt T.card * factor thin *
    gain (thickness f g) * edgeNorm R x y

variable {S T s t P D : Finset ℕ} {i j : ℕ} {E : Finset (ℕ × ℕ)}
    {thin : Bool} {x y : ℕ → ℝ} {M : ℝ}

lemma State.locate (H : State S T P s t D) (hP : Primes P)
    (hi : i ∈ s) (hj : j ∈ t) (hs : PosSet S) (ht : PosSet T)
    (cs : Covers P S) (ct : Covers P T) (n : ℕ → ℕ) :
    Located (clean s t P D E n) (anchor P D n i) (anchor P D n j) := by
  refine ⟨anchor_pos hP D n i,anchor_pos hP D n j,?_,?_⟩
  · rintro ⟨u,v⟩ he
    obtain ⟨hab,_,hne⟩ := mem_filter.mp he
    obtain ⟨hu,hv⟩ := mem_product.mp hab
    exact clean_red hP H hi hj hu hv (hs _ (H.left hu)) (ht _ (H.right hv))
      (cs.sub H.left) (ct.sub H.right) hne
  rintro ⟨u,v⟩ he
  obtain ⟨hab,_,hne⟩ := mem_filter.mp he
  obtain ⟨hu,hv⟩ := mem_product.mp hab
  refine clean_red hP H.flip hj hi hv hu (ht _ (H.right hv)) (hs _ (H.left hu))
    (ct.sub H.right) (cs.sub H.left) ?_
  intro p hp
  specialize hne p hp
  unfold drift at *
  simp only at hne
  tauto

lemma Win.kept_norm (H : Win thin E S T P s t D x y M) (hP : Primes P)
    (hi : i ∈ s) (hj : j ∈ t) {n : ℕ → ℕ}
    (hn : (72/100:ℝ) ≤ ∑ e ∈ clean s t P D E n, mass (pay thin E P D) x y M e.1 e.2) :
    (72/100)*M ≤ factor thin * gain (thickness (anchor P D n i) (anchor P D n j)) *
      edgeNorm (clean s t P D E n) (fun u => if u ∈ s then x u else 0)
        (fun v => if v ∈ t then y v else 0) := by
  unfold mass at hn
  rw [← sum_div,le_div_iff₀ H.pos] at hn
  unfold edgeNorm
  rw [mul_sum]
  refine hn.trans (sum_le_sum ?_)
  rintro ⟨u,v⟩ h
  obtain ⟨hu,hv⟩ := mem_product.mp (mem_filter.mp h).1
  dsimp only at hu hv ⊢
  rw [if_pos hu, if_pos hv,mul_assoc]
  exact mul_le_mul_of_nonneg_right (pay_bound H.toState hP hi hj hu hv n)
    (mul_nonneg (wt_nonneg (prob_nn H.xl _)) (wt_nonneg (prob_nn H.yr _)))

lemma start_win (hE : E ⊆ S ×ˢ T) (hs : PosSet S) (ht : PosSet T)
    (cs : Covers P S) (ct : Covers P T) (he : 0 < ∑ e ∈ E, edgeWt thin e) :
    ∃ s t D x y M, Win thin E S T P s t D x y M := by
  have e : ∃ a ∈ E, 0 < edgeWt thin a := by
    by_contra! g
    exact he.not_ge (sum_nonpos g)
  obtain ⟨⟨u,v⟩,ee,h0⟩ := e
  obtain ⟨hu,hv⟩ := mem_product.mp (hE ee)
  have h1 := prob_uniform (show S.Nonempty from ⟨u,hu⟩)
  have h2 := prob_uniform (show T.Nonempty from ⟨v,hv⟩)
  refine optimize ⟨u,hu⟩ ⟨v,hv⟩ ⟨_,h1,_,h2,?_⟩
  have a := wt_pos (inv_pos.mpr (show (0:ℝ) < S.card by exact_mod_cast card_pos.mpr ⟨u,hu⟩))
  have b := wt_pos (inv_pos.mpr (show (0:ℝ) < T.card by exact_mod_cast card_pos.mpr ⟨v,hv⟩))
  have r : 0 < pay thin E P ∅ u v := by
    rw [initial_entry thin ee (hs u hu) (ht v hv) (cs u hu) (ct v hv)]
    exact h0
  apply sum_pos'
  · exact fun _ _ => sum_nonneg fun _ _ =>
      mul_nonneg (mul_nonneg (pay_nn ..) a.le) b.le
  exact ⟨u,hu,sum_pos' (fun _ _ => mul_nonneg (mul_nonneg (pay_nn ..) a.le) b.le)
    ⟨v,hv,mul_pos (mul_pos r a) b⟩⟩

lemma extract (hE : E ⊆ S ×ˢ T) (hs : PosSet S) (ht : PosSet T)
    (he : 0 < ∑ e ∈ E, edgeWt thin e) :
    ∃ R f g x y, Extracted thin E S T R f g x y := by
  obtain ⟨P,hP,cs,ct⟩ := cover_exists S T
  obtain ⟨s,t,D,x,y,M,H⟩ := start_win hE hs ht cs ct he
  obtain ⟨i,hi⟩ := H.left_ne
  obtain ⟨j,hj⟩ := H.right_ne
  obtain ⟨n,hn⟩ := H.retain hP
  refine ⟨_,_,_,_,_,H.locate hP hi hj hs ht cs ct n,fun e h => (mem_filter.mp h).2.1,
    prob_sub H.left H.xl,prob_sub H.right H.yr,?_⟩
  have a := total_initial H hE hs ht cs ct
  have b := H.kept_norm hP hi hj hn
  have c := mul_le_mul_of_nonneg_left b (mul_nonneg
    (wt_nonneg (Nat.cast_nonneg S.card)) (wt_nonneg (Nat.cast_nonneg T.card)))
  linarith only [a,c]

end Runner
