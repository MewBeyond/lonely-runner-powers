import Orbit.Carrier

noncomputable section
open Finset
namespace Runner
open MeasureTheory

variable {D v u : ℕ} {S : Finset ℕ} {c r : ℕ → ℝ} {x y : ℝ}

lemma grid_min (hv : v ∈ S) (hx : onGrid c v x) :
    ∃ u ∈ S, u ≤ v ∧ slowest S c u x := by
  classical
  let C := S.filter (fun j => onGrid c j x)
  have h : v ∈ C := mem_filter.mpr ⟨hv,hx⟩
  have h0 : C.Nonempty := ⟨v,h⟩
  obtain ⟨hu,hg⟩ := mem_filter.mp (C.min'_mem h0)
  exact ⟨C.min' h0,hu,C.min'_le v h,hg,fun j hj he => C.min'_le j (mem_filter.mpr ⟨hj,he⟩)⟩

lemma Lattice.to_site (hc : Lattice D S c) (hs : PosSet S) (hd : 0 < D)
    (hv : v ∈ S) (hg : slowest S c v y) :
    ∃ i ∈ range (D*v), ∃ j : ℤ, y = site (D*v) i + j ∧
      selector D S c (D*v) i = 1 := by
  obtain ⟨m,hm⟩ := hc v hv
  obtain ⟨n,hn⟩ := hg.1
  have hp := Nat.mul_pos hd (hs _ hv)
  obtain ⟨i,hi,j,he⟩ := normalize_node hp (D*n+m)
  have e := congrArg (Int.cast (R:=ℝ)) he
  push_cast at e
  have hy : y = site (D*v) i + j := by
    rw [← sub_eq_iff_eq_add,site,eq_div_iff (Nat.cast_ne_zero.mpr hp.ne')]
    push_cast
    linarith only [hm,e,congrArg ((D:ℝ)*·) hn]
  refine ⟨i,hi,j,hy,?_⟩
  rw [selector_eq hd]
  apply bit_on
  rw [hy] at hg
  exact (slowest.congr hv (fun u _ => onGrid.period c u _ j)).mp hg

lemma Lattice.retains (hc : Lattice D S c) (hs : PosSet S) (hd : 0 < D)
    (hv : v ∈ S) (hg : slowest S c v y)
    (hl : -r v ≤ x-y) (hr : x-y < r v) :
    x ∈ occupied (carriers D S) (selector D S c) (deck D r) := by
  obtain ⟨i,hi,j,hy,ht⟩ := hc.to_site hs hd hv hg
  have hi' : (D*v,i) ∈ slots (carriers D S) :=
    mem_slots.mpr ⟨mem_image_of_mem (D*·) hv,hi⟩
  unfold occupied
  change 0 < ∑ z ∈ slots (carriers D S), light (selector D S c) z *
    (deck D r z.1).test (x-center z)
  refine lt_of_lt_of_le (b:=light (selector D S c) (D*v,i) *
      (deck D r (D*v)).test (x-center (D*v,i))) ?_ (single_le_sum (f:=fun z : Slot =>
        light (selector D S c) z * (deck D r z.1).test (x-center z))
        (fun _ _ => mul_nonneg (bit_nn _) (Tile.test_nn ..)) hi')
  have hg' : x-center (D*v,i) ∈ (deck D r (D*v)).periodized := by
    rw [deck_at hd]
    refine ⟨j,?_⟩
    rw [show x-center (D*v,i)-j = x-y by rw [hy];unfold center;dsimp;ring]
    exact ⟨(neg_le_neg (le_max_left ..)).trans hl,hr.trans_le (le_max_left ..)⟩
  rw [Tile.test,chi_pos hg',show light (selector D S c) (D*v,i)=1 from ht]
  norm_num

lemma Lattice.area_recover (hc : Lattice D S c) (hs : PosSet S) (hd : 0 < D)
    (hr : ∀ u ∈ S, ∀ v ∈ S, u ≤ v → r v ≤ r u) :
    area (blanket S c r) ≤ area (occupied (carriers D S) (selector D S c) (deck D r)) := by
  let B := Set.range fun z : ℕ × ℤ => node c z.1 z.2 + r z.1
  have hB : area B = 0 := by
    rw [area,measureReal_def,measure_mono_null Set.inter_subset_right
      (show volume B = 0 from (Set.countable_range _).measure_zero _),ENNReal.toReal_zero]
  have h : blanket S c r ⊆ occupied (carriers D S) (selector D S c) (deck D r) ∪ B := by
    intro x hx
    obtain ⟨v,hv,n,hn⟩ := (blanket_mem hs).mp hx
    obtain ⟨u,hu,h,g⟩ := grid_min hv ((onGrid.node (hs v hv)).mpr ⟨n,rfl⟩)
    obtain ⟨hl,hg⟩ := abs_le.mp hn
    rcases hg.eq_or_lt with he|he
    · exact .inr ⟨(v,n),by dsimp;linarith⟩
    exact .inl (hc.retains hs hd hu g ((neg_le_neg (hr _ hu _ hv h)).trans hl)
      (he.trans_le (hr _ hu _ hv h)))
  exact (area_mono h).trans ((area_union ..).trans (by rw [hB,add_zero]))

end Runner
