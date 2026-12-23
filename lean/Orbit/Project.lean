import Orbit.KernelWeights

noncomputable section
open Finset
namespace Runner

variable {s t S T P D : Finset ℕ} {p i j : ℕ} {thin : Bool} {E : Finset (ℕ × ℕ)}
    {x y : ℕ → ℝ} {M : ℝ}

def Flat (s D : Finset ℕ) := ∀ p ∈ D, ∀ i ∈ s, ∀ j ∈ s, ord p i = ord p j

structure State (S T P s t D : Finset ℕ) : Prop where
  left : s ⊆ S
  right : t ⊆ T
  left_ne : s.Nonempty
  right_ne : t.Nonempty
  sub : D ⊆ P
  fl : Flat s D
  fr : Flat t D

lemma Flat.extend (h : Flat s D) (p i : ℕ) : Flat (cut s (ord p) i) (insert p D) := by
  intro q hq u hu v hv
  obtain ⟨hu,hui⟩ := mem_filter.mp hu
  obtain ⟨hv,hvi⟩ := mem_filter.mp hv
  rcases mem_insert.mp hq with eq|hq
  · subst q; exact hui.trans hvi.symm
  exact h q hq u hu v hv

lemma State.start (hs : S.Nonempty) (ht : T.Nonempty) (P : Finset ℕ) :
    State S T P S T ∅ :=
  ⟨Subset.rfl,Subset.rfl,hs,ht,empty_subset _,fun _ h => (notMem_empty _ h).elim,
    fun _ h => (notMem_empty _ h).elim⟩

lemma State.more (H : State S T P s t D) (hp : p ∈ P)
    (hi : (cut s (ord p) i).Nonempty) (hj : (cut t (ord p) j).Nonempty) :
    State S T P (cut s (ord p) i) (cut t (ord p) j) (insert p D) :=
  ⟨(filter_subset ..).trans H.left,(filter_subset ..).trans H.right,hi,hj,
    insert_subset hp H.sub,H.fl.extend _ _,H.fr.extend _ _⟩

structure Win (thin : Bool) (E : Finset (ℕ × ℕ))
    (S T P s t D : Finset ℕ) (x y : ℕ → ℝ) (M : ℝ) : Prop extends
    State S T P s t D, Balanced s t (pay thin E P D) x y M where
  top : ∀ a b C, State S T P a b C → ∀ u ∈ simplex a, ∀ v ∈ simplex b,
    score a b (pay thin E P C) u v ≤ M

/-- A finite collection of continuous optimizations. -/
lemma best_in {ι : Type*} (I : Finset ι) (hi : I.Nonempty) (A : ι → Set ℝ)
    (he : ∀ i ∈ I, ∃ v ∈ A i, ∀ u ∈ A i, u ≤ v) :
    ∃ i ∈ I, ∃ v ∈ A i, ∀ j ∈ I, ∀ u ∈ A j, u ≤ v := by
  classical
  let f := fun i => if h : i ∈ I then Classical.choose (he i h) else 0
  have hb : ∀ i ∈ I, f i ∈ A i ∧ ∀ u ∈ A i, u ≤ f i := by
    intro i h
    unfold f
    rw [dif_pos h]
    exact Classical.choose_spec (he i h)
  obtain ⟨i,h,hm⟩ := exists_max_image I f hi
  exact ⟨i,h,f i,(hb i h).1,fun j hj u hu => ((hb j hj).2 u hu).trans (hm j hj)⟩

lemma optimize (hs : S.Nonempty) (ht : T.Nonempty)
    (he : ∃ x ∈ simplex S, ∃ y ∈ simplex T, 0 < score S T (pay thin E P ∅) x y) :
    ∃ s t D x y M, Win thin E S T P s t D x y M := by
  classical
  let I := (S.powerset ×ˢ T.powerset ×ˢ P.powerset).filter fun a =>
    State S T P a.1 a.2.1 a.2.2
  have mem : ∀ s t D, (s,t,D) ∈ I ↔ State S T P s t D := by
    intro s t D
    rw [mem_filter,mem_product,mem_product,mem_powerset,mem_powerset,mem_powerset]
    exact ⟨fun h => h.2,fun h => ⟨⟨h.left,h.right,h.sub⟩,h⟩⟩
  let A := fun a : Finset ℕ × Finset ℕ × Finset ℕ =>
    {m : ℝ | ∃ x ∈ simplex a.1, ∃ y ∈ simplex a.2.1,
      score a.1 a.2.1 (pay thin E P a.2.2) x y = m}
  have start := (mem _ _ _).mpr (State.start hs ht P)
  have h : ∀ i ∈ I, ∃ v ∈ A i, ∀ u ∈ A i, u ≤ v := by
    rintro ⟨s,t,D⟩ hi
    have st := (mem _ _ _).mp hi
    obtain ⟨x,hx,y,hy,hb⟩ := score_max st.left_ne st.right_ne (pay thin E P D)
    refine ⟨_, ⟨x,hx,y,hy,rfl⟩,?_⟩
    rintro _ ⟨u,hu,v,hv,rfl⟩
    exact hb _ hu _ hv
  obtain ⟨⟨s,t,D⟩,hi,M,⟨x,hx,y,hy,eq⟩,hm⟩ := best_in I ⟨_,start⟩ A h
  have h0 := (mem _ _ _).mp hi
  have hp : 0 < M := by
    obtain ⟨u,hu,v,hv,hp⟩ := he
    exact hp.trans_le (hm _ start _ ⟨u,hu,v,hv,rfl⟩)
  exact ⟨s,t,D,x,y,M,h0,⟨fun _ _ _ _ => pay_nn ..,hx,hy,hp,eq,
    fun u hu v hv => hm _ hi _ ⟨u,hu,v,hv,rfl⟩⟩,
    fun _ _ _ ha u hu v hv => hm _ ((mem _ _ _).mpr ha) _ ⟨u,hu,v,hv,rfl⟩⟩

end Runner
