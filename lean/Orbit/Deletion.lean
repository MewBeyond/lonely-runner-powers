import Orbit.Progressions

noncomputable section
open Finset
namespace Runner

variable {k Z e C b δ μ M : ℝ} {S T W : Finset ℕ} {c : ℕ → ℝ} {D : ℕ}

lemma Lattice.sub (H : Lattice D S c) (h : T ⊆ S) : Lattice D T c :=
  fun v g => H v (h g)

lemma union_hits (k : ℝ) (T W : Finset ℕ) (c : ℕ → ℝ) (μ : ℝ) :
    area (hits k (T ∪ W) c μ) ≤ area (hits k T c μ) + area (hits k W c μ) := by
  apply le_trans _ (area_union ..)
  refine area_mono fun t ht => ?_
  obtain ⟨v,h,hv⟩ := mem_hits.mp ht
  rcases mem_union.mp h with h1|h2
  · exact .inl (mem_hits.mpr ⟨v,h1,hv⟩)
  exact .inr (mem_hits.mpr ⟨v,h2,hv⟩)

lemma surv_delete (k : ℝ) (S T : Finset ℕ) (c : ℕ → ℝ) (μ : ℝ) :
    survival k (S \ T) c μ ≤ survival k S c μ + area (hits k T c μ) := by
  refine le_trans (area_mono ?_) (area_union ..)
  intro t ht
  by_cases h : t ∈ good k T c μ
  · refine .inl fun v hv => ?_
    by_cases g : v ∈ T
    · exact h v g
    exact ht v (mem_sdiff.mpr ⟨hv,g⟩)
  exact .inr h

lemma delete_cheap (hk : 0 < k) (hn : (S.card:ℝ) ≤ k) (c : ℕ → ℝ) (μ : ℝ) (hd : 0 < δ) :
    ∃ R ⊆ S, survival k R c μ ≤ survival k S c μ + δ ∧
    ∀ T ⊆ R, T.Nonempty → δ*T.card/k < area (hits k T c μ) := by
  let F := S.powerset.filter fun T => area (hits k T c μ) ≤ δ*T.card/k
  have h0 : hits k ∅ c μ = ∅ := by ext; simp [mem_hits]
  have he : ∅ ∈ F := by simp [F,h0]
  obtain ⟨W,hw,hm⟩ := exists_max_image F Finset.card ⟨_,he⟩
  obtain ⟨g,u⟩ := mem_filter.mp hw
  have hg := mem_powerset.mp g
  refine ⟨S \ W,sdiff_subset,(surv_delete ..).trans (add_le_add le_rfl (u.trans ?_)),?_⟩
  · rw [div_le_iff₀ hk]
    exact mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr (card_le_card hg)).trans hn) hd.le
  intro T h ht
  by_contra! h1
  have h2 : Disjoint W T := disjoint_left.mpr fun _ hw ht => (mem_sdiff.mp (h ht)).2 hw
  have hu : W ∪ T ∈ F := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (union_subset hg (h.trans sdiff_subset)),?_⟩
    rw [card_union_of_disjoint h2,Nat.cast_add,mul_add,add_div]
    exact (union_hits ..).trans (add_le_add u h1)
  have h3 := hm _ hu
  rw [card_union_of_disjoint h2] at h3
  have := card_pos.mpr ht
  omega

/-- Quantitative deletion. The progression threshold and density depend
only on the specified constants, even for unbounded speeds. -/
theorem reduce_pairs (hz : 0 < Z) (he : 0 < e) (hd : 0 < δ) (hD : 0 < D)
    (hm : 0 < M) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ {k : ℝ} {S : Finset ℕ} {c : ℕ → ℝ} {μ : ℝ},
    0 < k → (S.card:ℝ) ≤ k → PosSet S → Lattice D S c → 0 < μ → μ ≤ M →
    FewMultiples k C ε S →
    ∃ R ⊆ S, Few k Z e R ∧ survival k R c μ ≤ survival k S c μ + δ := by
  let b := bundleFrac Z e
  let A := bundleArea Z e
  have hb : 0 < b := (bundle_pos hz he).1
  have ha : 0 < A := (bundle_pos hz he).2.2
  obtain ⟨P,hp,hj⟩ := invMass_unbounded (512*(D:ℝ)*M*A/(δ*b))
  have h0 := cycle_pos hp
  have hj' : 0 < invMass P := (by positivity : 0 < 512*(D:ℝ)*M*A/(δ*b)).trans hj
  refine ⟨max 1 A,le_max_left ..,b/(2*cycleLen P),by positivity,?_⟩
  intro k S c μ hk hn hs hc hμ hM H
  obtain ⟨R,hR,h1,g⟩ := delete_cheap hk hn c μ hd
  refine ⟨R,hR,?_,h1⟩
  by_contra h
  have hr : PosSet R := fun _ h => hs _ (hR h)
  obtain ⟨f,U,V,T,F⟩ := dense_packet hr
    ((Nat.cast_le.mpr (card_le_card hR)).trans hn) hk hz he h
  have hv := packet_tall F hr hb hk h0 ((H.sub hR).shrink hk.le (le_max_right ..))
  have hu := packet_cheap F hr hk hD (hc.sub (F.sub.trans hR)) hμ.le hp hj' hv
  have ht : 0 < (T.card:ℝ) := (mul_pos hb hk).trans_le F.size
  have hu' : 512*(D:ℝ)*μ*A/invMass P ≤ δ*b := by
    rw [div_le_iff₀ hj',mul_comm (δ*b)]
    apply le_trans _ ((div_lt_iff₀ (mul_pos hd hb)).mp hj).le
    gcongr
  have hl : δ*b ≤ δ*T.card/k := by
    rw [le_div_iff₀ hk,mul_assoc]
    exact mul_le_mul_of_nonneg_left F.size hd.le
  exact (g T F.sub (card_pos.mp (by exact_mod_cast ht))).not_ge (hu.trans (hu'.trans hl))

end Runner
