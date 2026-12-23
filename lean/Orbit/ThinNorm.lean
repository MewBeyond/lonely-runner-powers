import Orbit.GraphNorm

noncomputable section
open Finset
namespace Runner

variable {R E : Links} {S T : Finset ℕ} {x y : ℕ → ℝ} {i j f g : ℕ} {e A D : ℝ}

lemma rect.norm_thin (H : rect e A D R f g) (h : R ⊆ S ×ˢ T)
    (hs : PosSet S) (ht : PosSet T) (hf : 0 < f) (hg : 0 < g)
    (hx : x ∈ simplex S) (hy : y ∈ simplex T)
    (he : 0 ≤ e) (he' : e < 1) (ha : 0 ≤ A) (hd : 0 ≤ D) :
    edgeNorm R x y ^ 4 ≤ ((1+e*A)/(1-e))*((1+e*D)/(1-e)) := by
  let z := ((1+e*A)/(1-e))*((1+e*D)/(1-e))
  let L := Real.sqrt z
  have l : 0 ≤ L := Real.sqrt_nonneg _
  have u : 0 < 1-e := by linarith
  have eL : L^2 = z := Real.sq_sqrt (by unfold z; positivity)
  have hr := grid_schur h hx hy (fun i _ => row_inv R i l)
    (fun j _ => row_inv (rev R) j l) (by
      intro i j h0
      obtain ⟨hi,hj⟩ := mem_product.mp (h h0)
      have r := deg_pos h0
      have c : 0 < degree (rev R) j := deg_pos (show (j,i) ∈ rev R from mem_rev.mpr h0)
      refine ⟨by positivity,by positivity,?_⟩
      rw [div_mul_div_comm, le_div_iff₀ (by positivity),one_mul,← sq, eL]
      exact H.degree_prod h0 (hs _ hi) (ht _ hj) hf hg he he' ha hd)
  have hh := (pow_le_pow_left₀ (sq_nonneg _) hr 2).trans_eq eL
  rw [← pow_mul] at hh
  exact hh

def inBox (e A D : ℝ) (E : Links) :=
  ∀ p ∈ E, (1-e)*A ≤ co p.1 p.2 ∧ co p.1 p.2 ≤ A ∧
           (1-e)*D ≤ co p.2 p.1 ∧ co p.2 p.1 ≤ D

lemma Located.to_rect (H : Located R f g) (hs : R ⊆ E) (b : inBox e A D E) :
    rect e (A/co f g) (D/co g f) R f g := by
  intro i j he
  obtain ⟨a,c,d,r⟩ := b _ (hs he)
  have fg := co_pos H.fp g
  have gf := co_pos H.gp f
  have h1 : co i j = co f g * (co i f * co g j) := by
    unfold co; exact_mod_cast H.first _ he
  have h2 : co j i = co g f * (co j g * co f i) := by
    unfold co; exact_mod_cast H.second _ he
  dsimp only at a c d r
  rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ fg,le_div_iff₀ fg,div_le_iff₀ gf,le_div_iff₀ gf]
  simp only [h1,h2] at a c d r
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

lemma Extracted.edges {thin : Bool} (H : Extracted thin E S T R f g x y)
    (he : 0 < ∑ e ∈ E, edgeWt thin e) : R.Nonempty := by
  by_contra hn
  have a := H.kept
  rw [not_nonempty_iff_eq_empty.mp hn, edgeNorm, sum_empty, mul_zero] at a
  linarith

lemma rect.sides (h : rect e A D R f g) (hR : R.Nonempty)
    (h0 : R ⊆ S ×ˢ T) (hs : PosSet S) (ht : PosSet T) (hf : 0 < f) (hg : 0 < g) :
    1 ≤ A ∧ 1 ≤ D := by
  obtain ⟨⟨i,j⟩,he⟩ := hR
  obtain ⟨_,hl,_,hr⟩ := h _ _ he
  obtain ⟨hi,hj⟩ := mem_product.mp (h0 he)
  exact ⟨(one_le_mul_of_one_le_of_one_le (co_ge (hs _ hi) _) (co_ge hg _)).trans hl,
    (one_le_mul_of_one_le_of_one_le (co_ge hf _) (co_ge (ht _ hj) _)).trans hr⟩

end Runner
