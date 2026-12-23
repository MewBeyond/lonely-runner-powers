import Orbit.Owners

noncomputable section
open Finset
namespace Runner

def carriers (D : ℕ) (S : Finset ℕ) := S.image (D*·)

variable {D v u : ℕ} {S : Finset ℕ} {c : ℕ → ℝ} {k M Z e : ℝ}

lemma carriers_pos (hs : PosSet S) (hd : 0 < D) : PosSet (carriers D S) := by
  intro q hq
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hq
  exact Nat.mul_pos hd (hs _ hv)

lemma carriers_inj (S : Finset ℕ) (hd : 0 < D) : Set.InjOn (D*·) ↑S :=
  fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hd h

lemma Few.carriers_scale (hf : Few k Z e S) (hd : 0 < D) :
    Few k Z e (carriers D S) := by
  let φ := fun z : ℕ × ℕ => (D*z.1,D*z.2)
  have h : lowPairs k Z (carriers D S) ⊆ (lowPairs k Z S).image φ := by
    rintro ⟨a,b⟩ g
    obtain ⟨hu,h⟩ := mem_filter.mp g
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (mem_product.mp hu).1
    obtain ⟨j,hj,rfl⟩ := mem_image.mp (mem_product.mp hu).2
    exact mem_image.mpr ⟨(i,j),mem_filter.mpr ⟨mem_product.mpr ⟨hi,hj⟩,by
      simpa only [high_scale hd] using h⟩,rfl⟩
  exact le_trans (Nat.cast_le.mpr ((card_le_card h).trans card_image_le)) hf

lemma slowest_unique (hd : 0 < D) (hs : PosSet S) (c : ℕ → ℝ)
    (i : Slot) (hi : i ∈ slots (carriers D S))
    (j : Slot) (hj : j ∈ slots (carriers D S))
    (a : light (selector D S c) i = 1) (b : light (selector D S c) j = 1)
    (g : center i = center j) : i = j := by
  obtain ⟨q,m⟩ := i
  obtain ⟨r,n⟩ := j
  change (q,m) ∈ _ at hi
  obtain ⟨u,hu,hq⟩ := mem_image.mp (mem_slots.mp hi).1
  obtain ⟨v,hv,hr⟩ := mem_image.mp (mem_slots.mp hj).1
  change D*u = q at hq
  change D*v = r at hr
  subst q r
  change site (D*u) m = site (D*v) n at g
  change selector _ _ _ (D*u) m = 1 at a
  change selector _ _ _ (D*v) n = 1 at b
  rw [selector_eq hd,g] at a
  rw [selector_eq hd] at b
  have ha : slowest S c u (site (D*v) n) := by
    by_contra h
    rw [bit_off h] at a
    exact zero_ne_one a
  have hb : slowest S c v (site (D*v) n) := by
    by_contra h
    rw [bit_off h] at b
    exact zero_ne_one b
  have : u=v := le_antisymm (ha.2 _ hv hb.1) (hb.2 _ hu ha.1)
  subst u
  have hp : (↑(D*v):ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mul_pos hd (hs _ hv)).ne'
  rw [site,site,div_left_inj' hp] at g
  rw [Nat.cast_injective g]

def centeredTile (x : ℝ) : Tile :=
  ⟨-max x 0,max x 0,neg_le_self (le_max_right ..)⟩
def deck (D : ℕ) (r : ℕ → ℝ) : Schedule := fun q => centeredTile (r (q/D))

lemma deck_at (hd : 0 < D) (r : ℕ → ℝ) (v : ℕ) :
    deck D r (D*v) = centeredTile (r v) := by
  rw [deck,Nat.mul_div_cancel_left _ hd]

variable {r : ℕ → ℝ}

lemma Lattice.layout (hd : 0 < D) (hs : PosSet S) (hc : Lattice D S c)
    (hr : ∀ v ∈ S, 0 ≤ r v) (hb : ∀ v ∈ S, r v ≤ M/(2*k*(D*v:ℕ))) :
    Layout D (carriers D S) k M (selector D S c) (deck D r) where
  labels := by
    intro q hq
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hq
    exact hc.labels hs hd hv
  fit := by
    intro q hq
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hq
    simp only [deck_at hd,Tile.fits,centeredTile,max_eq_left (hr v hv),neg_div]
    exact ⟨neg_le_neg (hb _ hv),hb _ hv⟩
  binary i _ := by
    by_cases h : slowest S c (i.1/D) (center i)
    · exact .inr (bit_on h)
    exact .inl (bit_off h)
  unique := slowest_unique hd hs c

lemma Lattice.deck_budget (hd : 0 < D) (hs : PosSet S) (hc : Lattice D S c)
    (hr : ∀ v ∈ S, 0 ≤ r v) :
    totalMass (carriers D S) (selector D S c) (deck D r) ≤ ∑ v ∈ S, v*(2*r v) := by
  rw [totalMass,carriers,sum_image (carriers_inj _ hd)]
  refine sum_le_sum fun v hv => ?_
  rw [Tile.massAt,deck_at hd,Tile.len,centeredTile]
  simp only [max_eq_left (hr _ hv),sub_neg_eq_add,← two_mul]
  rw [mul_comm (v:ℝ)]
  exact mul_le_mul_of_nonneg_left (hc.budget hs hd hv) (mul_nonneg (by norm_num) (hr v hv))

end Runner
