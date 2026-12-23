import Orbit.SparseRuns
import Orbit.InitialPositions

noncomputable section
open Finset
namespace Runner
namespace Trio
open Graphs

variable {S : Finset ℕ} {q : Row}

def signature (q : Row) (v : ℕ) := -(q.2.2 * v)

def edgeGraph (he : S.Nonempty) (hf : full q) : Graph where
  S := castSet S
  P := S.image (signature q)
  a := q.1
  b := q.2.1
  left := hf.1
  right := hf.2.1
  cap := by rw [cast_size]; exact card_image_le
  positive := he.image _

lemma second_mem {u : Cell} (hu : u ∈ fixedSet S q) :
    (u.2.1:ℤ) ∈ castSet S :=
  mem_image.mpr ⟨_,mem_project.mp (mem_filter.mp hu).1 Slot.y,rfl⟩

lemma first_mem (he : S.Nonempty) (hf : full q) {u : Cell} (hu : u ∈ fixedSet S q) :
    (u.1:ℤ) ∈ (edgeGraph he hf).neighborhood u.2.1 := by
  obtain ⟨h,e⟩ := mem_filter.mp hu
  refine mem_filter.mpr ⟨mem_image.mpr ⟨_,mem_project.mp h Slot.x,rfl⟩,?_⟩
  exact mem_image.mpr ⟨_,mem_project.mp h Slot.z,(eq_neg_of_add_eq_zero_left e).symm⟩

lemma fixed_edge_inj (hf : full q) {u v : Cell} (hu : u ∈ fixedSet S q)
    (hv : v ∈ fixedSet S q) (h : (u.2.1:ℤ) = v.2.1) (hx : (u.1:ℤ) = v.1) : u=v := by
  have ht := (mem_filter.mp hu).2
  have hw := (mem_filter.mp hv).2
  rw [dot,dir,hx,h,← hw] at ht
  exact Prod.ext (Nat.cast_injective hx)
    (Prod.ext (Nat.cast_injective h) (Nat.cast_injective
      (mul_left_cancel₀ hf.2.2 (add_left_cancel ht))))

lemma fixed_edges (he : S.Nonempty) (hf : full q) :
    ((fixedSet S q).card:ℝ) ≤ ∑ y ∈ (edgeGraph he hf).S,
      (((edgeGraph he hf).neighborhood y).card:ℝ) := by
  apply card_groups (fun u : Cell => (u.2.1:ℤ))
    _ (fun y => (((edgeGraph he hf).neighborhood y).card:ℝ)) (fun _ => second_mem)
  intro y _ J hj h
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (fun u : Cell => (u.1:ℤ))
  · intro u hu
    rw [← h u hu]
    exact first_mem he hf (hj hu)
  exact fun u hu v hv => fixed_edge_inj hf (hj hu) (hj hv) ((h u hu).trans (h v hv).symm)

end Trio
end Runner
