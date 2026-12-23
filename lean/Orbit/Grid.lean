import Orbit.GeoCore

/-! A coordinate splits a weighted rectangle into valuation cells. The
marginal identities come from the extremizing probability vectors. -/

noncomputable section
open Finset
namespace Runner

def box (a b : Finset ℕ) (f : ℕ → ℕ → ℝ) : ℝ :=
  ∑ i ∈ a, ∑ j ∈ b, f i j

def cut (a : Finset ℕ) (f : ℕ → ℕ) (i : ℕ) := a.filter fun u => f u = i
def fiberMass (a : Finset ℕ) (x : ℕ → ℝ) (f : ℕ → ℕ) (i : ℕ) :=
  ∑ u ∈ cut a f i, x u
def cell (s t : Finset ℕ) (f : ℕ → ℕ) (m : ℕ → ℕ → ℝ) (i j : ℕ) :=
  box (cut s f i) (cut t f j) m

variable {a b s t I : Finset ℕ} {f : ℕ → ℕ} {x y : ℕ → ℝ} {m : ℕ → ℕ → ℝ}

lemma box_swap (a b : Finset ℕ) (m : ℕ → ℕ → ℝ) :
    box a b m = box b a (fun j i => m i j) := sum_comm

lemma box_nonneg (h : ∀ i ∈ a, ∀ j ∈ b, 0 ≤ m i j) : 0 ≤ box a b m :=
  sum_nonneg fun i hi => sum_nonneg (h i hi)

lemma cell_sum (s : Finset ℕ) (x : ℕ → ℝ) (f : ℕ → ℕ) (a : Finset ℕ) :
    ∑ i ∈ a, fiberMass s x f i = ∑ u ∈ s with f u ∈ a, x u := by
  let U := s.filter fun u => f u ∈ a
  rw [← sum_fiberwise_of_maps_to (s:=U) (t:=a) (g:=f) (fun i hi => (mem_filter.mp hi).2)]
  refine sum_congr rfl fun i hi => ?_
  have : U.filter (fun j => f j = i) = cut s f i := by
    ext j
    simp only [U,cut,mem_filter]
    constructor
    · rintro ⟨⟨hj,_⟩,r⟩
      exact ⟨hj,r⟩
    rintro ⟨hj,r⟩
    exact ⟨⟨hj,r.symm ▸ hi⟩,r⟩
  rw [this]
  rfl

lemma box_lift (s t : Finset ℕ) (f : ℕ → ℕ) (m : ℕ → ℕ → ℝ)
    (a b : Finset ℕ) :
    box a b (cell s t f m) =
      box (s.filter fun i => f i ∈ a) (t.filter fun j => f j ∈ b) m := by
  unfold box cell
  rw [← cell_sum s (fun i => ∑ j ∈ t with f j ∈ b, m i j) f a]
  apply sum_congr rfl
  intro i hi
  unfold box fiberMass
  rw [sum_comm]
  exact sum_congr rfl fun u _ => cell_sum t (m u) f b

structure Grid (I : Finset ℕ) (m : ℕ → ℕ → ℝ) (x y : ℕ → ℝ) : Prop where
  xn : ∀ i ∈ I, 0 ≤ x i
  yn : ∀ i ∈ I, 0 ≤ y i
  xs : ∑ i ∈ I, x i = 1
  ys : ∑ i ∈ I, y i = 1
  mn : ∀ i ∈ I, ∀ j ∈ I, 0 ≤ m i j
  row : ∀ i ∈ I, ∑ j ∈ I, m i j = x i
  col : ∀ j ∈ I, ∑ i ∈ I, m i j = y j
  sub : ∀ a ⊆ I, ∀ b ⊆ I, box a b m ≤ wt (∑ i ∈ a, x i) * wt (∑ j ∈ b, y j)

lemma grid_marginal (hf : ∀ j ∈ t, f j ∈ I)
    (h : ∀ i ∈ s, ∑ j ∈ t, m i j = x i) (a : ℕ) :
    ∑ b ∈ I, cell s t f m a b = fiberMass s x f a := by
  unfold cell fiberMass box
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  exact (sum_fiberwise_of_maps_to hf (m i)).trans (h i (mem_filter.mp hi).1)

lemma Balanced.grid {K : ℕ → ℕ → ℝ} {M : ℝ} (H : Balanced s t K x y M)
    (hs : ∀ i ∈ s, f i ∈ I) (ht : ∀ j ∈ t, f j ∈ I) :
    Grid I (cell s t f (mass K x y M)) (fiberMass s x f) (fiberMass t y f) := by
  constructor
  · exact fun _ _ => sum_nonneg fun _ _ => prob_nn H.xl _
  · exact fun _ _ => sum_nonneg fun _ _ => prob_nn H.yr _
  · exact (sum_fiberwise_of_maps_to hs x).trans (prob_sum H.xl)
  · exact (sum_fiberwise_of_maps_to ht y).trans (prob_sum H.yr)
  · exact fun _ _ _ _ => box_nonneg fun i hi j hj =>
      H.mass_nn i (mem_filter.mp hi).1 j (mem_filter.mp hj).1
  · exact fun a _ => grid_marginal ht H.row a
  · intro b _
    refine Eq.trans ?_ (grid_marginal (m:=fun j i => mass K x y M i j) hs H.col b)
    exact sum_congr rfl fun _ _ => box_swap _ _ _
  · intro a _ b _
    rw [box_lift,cell_sum,cell_sum]
    exact H.sub (filter_subset _ _) (filter_subset _ _)

lemma Grid.swap (H : Grid I m x y) : Grid I (fun j i => m i j) y x where
  xn := H.yn
  yn := H.xn
  xs := H.ys
  ys := H.xs
  mn i hi j hj := H.mn j hj i hi
  row := H.col
  col := H.row
  sub a ha b hb := by rw [box_swap,mul_comm]; exact H.sub b hb a ha

end Runner
