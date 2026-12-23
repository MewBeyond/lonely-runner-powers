import Orbit.CheapPacket

/-! Uniformity here includes the dilation d. It may vary with the
size parameter and with the set of speeds. -/

noncomputable section
open Finset
namespace Runner

def progression (S : Finset ℕ) (d : ℕ) (Y : ℝ) :=
  S.filter fun n => d ∣ n ∧ 0 < n/d ∧ ((n/d:ℕ):ℝ) ≤ Y

/-- Uniform bound on all short progressions of multiples. -/
def FewMultiples (k C ε : ℝ) (S : Finset ℕ) :=
  ∀ d : ℕ, 0 < d → ((progression S d (C*k)).card:ℝ) ≤ ε*k

variable {S T W : Finset ℕ} {k C U V b ε : ℝ} {f L d n : ℕ}

lemma mem_progression :
    n ∈ progression S d U ↔ n ∈ S ∧ d ∣ n ∧ 0 < n/d ∧ ((n/d:ℕ):ℝ) ≤ U := mem_filter

lemma FewMultiples.sub (h : FewMultiples k C ε S) (ht : T ⊆ S) :
    FewMultiples k C ε T := by
  intro d hd
  apply le_trans _ (h d hd)
  exact Nat.cast_le.mpr (card_le_card fun _ hn => mem_filter.mpr
    ⟨ht (mem_filter.mp hn).1, (mem_filter.mp hn).2⟩)

lemma FewMultiples.shrink (h : FewMultiples k C ε S) (hk : 0 ≤ k) {A : ℝ} (ha : A ≤ C) :
    FewMultiples k A ε S := by
  intro d hd
  apply le_trans _ (h d hd)
  refine Nat.cast_le.mpr (card_le_card fun n hn => ?_)
  obtain ⟨h1,h2,h3,h4⟩ := mem_progression.mp hn
  exact mem_progression.mpr ⟨h1,h2,h3,h4.trans (mul_le_mul_of_nonneg_right ha hk)⟩

lemma quotient_multiple (hf : 0 < f) (n : ℕ) :
    0 < f / red f n ∧ n = (f / red f n) * red n f := by
  have hp := red_pos hf n
  have he := Nat.mul_div_cancel' (red_dvd f n)
  refine ⟨Nat.div_pos (Nat.le_of_dvd hf (red_dvd f n)) hp,?_⟩
  apply Nat.eq_of_mul_eq_mul_left hp
  rw [← mul_assoc,he,red_cross,mul_comm]

lemma packet_tall (H : Packet k C b S f U V T)
    (hs : PosSet S) (hb : 0 < b) (hk : 0 < k) (hl : 0 < L)
    (ha : FewMultiples k C (b/(2*L)) S) : (L:ℝ) ≤ V := by
  have ht : 0 < T.card := by
    exact_mod_cast (mul_pos hb hk).trans_le H.size
  obtain ⟨n,hn⟩ := card_pos.mp ht
  have hv : 1 ≤ V := le_trans (show (1:ℝ) ≤ red f n by
    exact_mod_cast (show 1 ≤ red f n from red_pos H.center n)) (H.sides n hn).2
  have hu : U ≤ C*k := (le_mul_of_one_le_right H.up.le hv).trans H.area
  let B := (spans V).filter (· ∣ f)
  let F := fun q => progression S (f/q) (C*k)
  have hg : T ⊆ B.biUnion F := by
    intro v h
    obtain ⟨hu',hv'⟩ := H.sides v h
    obtain ⟨hd,he⟩ := quotient_multiple H.center v
    refine mem_biUnion.mpr ⟨red f v,mem_filter.mpr ⟨
      (mem_spans H.vp.le).mpr ⟨red_pos H.center v,hv'⟩,red_dvd ..⟩,?_⟩
    refine mem_progression.mpr ⟨H.sub h,⟨_,he⟩,?_⟩
    have hx : v / (f / red f v) = red v f := by
      conv_lhs => lhs; rw [he]
      rw [Nat.mul_div_cancel_left _ hd]
    rw [hx]
    exact ⟨red_pos (hs _ (H.sub h)) f,le_trans hu' hu⟩
  have hc : ((B.biUnion F).card:ℝ) ≤ ∑ q ∈ B, ((F q).card:ℝ) := by
    exact_mod_cast (card_biUnion_le (s:=B) (t:=F))
  have hh := H.size.trans ((Nat.cast_le.mpr (card_le_card hg)).trans hc)
  have ht' : b*k ≤ ∑ _q ∈ B, b/(2*L) * k := by
    refine hh.trans (sum_le_sum fun q hq => ha _ ?_)
    obtain ⟨g,h⟩ := mem_filter.mp hq
    exact Nat.div_pos (Nat.le_of_dvd H.center h) ((mem_spans H.vp.le).mp g).1
  rw [sum_const,nsmul_eq_mul] at ht'
  have hj : (B.card:ℝ) ≤ V :=
    le_trans (Nat.cast_le.mpr (card_le_card (filter_subset ..))) (spans_card H.vp.le)
  have h' := ht'.trans (mul_le_mul_of_nonneg_right hj (by positivity))
  field_simp at h'
  linarith

end Runner
