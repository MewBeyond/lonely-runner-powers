import Orbit.TreeSums

noncomputable section
open Finset
namespace Runner
namespace Trio

variable {α β : Type*} {s : Finset α} {t : Finset β} {f : α → ℕ} {g : β → ℕ}
def massAt (s : Finset α) (f : α → ℕ) (n : ℕ) : ℝ := ((s.filter fun a => f a=n).card:ℝ)
def meetings (s : Finset α) (t : Finset β) (f : α → ℕ) (g : β → ℕ) :=
  ∑ a ∈ s, ∑ b ∈ t, if f a=g b then (1:ℝ) else 0

lemma massAt_nn (s : Finset α) (f : α → ℕ) (n : ℕ) :
    0 ≤ massAt s f n := Nat.cast_nonneg _

lemma meetings_massAt (s : Finset α) (t : Finset β) (f : α → ℕ) (g : β → ℕ) :
    meetings s t f g = ∑ a ∈ s, massAt t g (f a) := by
  refine sum_congr rfl fun a _ => ?_
  simp only [massAt,show ∀ y, f a=y ↔ y=f a from fun _ => eq_comm,sum_boole]

lemma meetings_fibers {I : Finset ℕ} (h : ∀ a ∈ s, f a ∈ I) (t : Finset β) (g : β → ℕ) :
    meetings s t f g = ∑ n ∈ I, massAt s f n * massAt t g n := by
  rw [meetings_massAt,← sum_fiberwise_of_maps_to h]
  refine sum_congr rfl fun n _ => ?_
  unfold massAt
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_congr rfl fun a ha => by rw [(mem_filter.mp ha).2]

lemma meetings_cost (s : Finset α) (t : Finset β) (f : α → ℕ) (g : β → ℕ) :
    2*meetings s t f g ≤ meetings s s f f + meetings t t g g := by
  let I := s.image f ∪ t.image g
  have h : ∀ a ∈ s, f a ∈ I := fun _ ha => mem_union_left _ (mem_image_of_mem _ ha)
  have e : ∀ b ∈ t, g b ∈ I := fun _ hb => mem_union_right _ (mem_image_of_mem _ hb)
  rw [meetings_fibers h,meetings_fibers h,meetings_fibers e,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun n _ => by nlinarith only [sq_nonneg (massAt s f n - massAt t g n)]

def twice (f : α → ℕ) (p : α × α) := f p.1 * f p.2
def TreeModel (s : Finset α) (f : α → ℕ) (d : ℕ) : Prop :=
  (∀ a ∈ s, 0 < f a) ∧ ∀ n, 0 < n → massAt s f n ≤ trees d n
variable {d : ℕ}

lemma start_model (T : ℕ) : TreeModel (Icc 1 T) id 0 := by
  refine ⟨fun _ h => (mem_Icc.mp h).1,fun n _ => ?_⟩
  rw [trees_zero,massAt]
  exact_mod_cast card_le_one.mpr fun a ha b hb =>
    (show a=n from (mem_filter.mp ha).2).trans (show b=n from (mem_filter.mp hb).2).symm

lemma TreeModel.pair (h : TreeModel s f d) : TreeModel (s ×ˢ s) (twice f) (d+1) := by
  refine ⟨fun p hp => mul_pos (h.1 _ (mem_product.mp hp).1) (h.1 _ (mem_product.mp hp).2),?_⟩
  intro n hn
  let Q := (s ×ˢ s).filter (fun p => twice f p = n)
  have hg : Set.MapsTo (fun p : α × α => f p.1) ↑Q ↑n.divisors := by
    intro p hp
    exact Nat.mem_divisors.mpr ⟨⟨f p.2,(mem_filter.mp hp).2.symm⟩,hn.ne'⟩
  change (Q.card:ℝ) ≤ _
  rw [card_eq_sum_card_fiberwise hg,Nat.cast_sum,trees_succ]
  refine sum_le_sum fun a ha => ?_
  refine le_trans ?_ (mul_le_mul (h.2 _ (Nat.pos_of_mem_divisors ha)) (h.2 _ (quotient_pos ha))
    (massAt_nn ..) (trees_nn ..))
  unfold massAt
  rw [← Nat.cast_mul,← card_product,Nat.cast_le]
  refine card_le_card fun p hp => ?_
  obtain ⟨hp,he⟩ := mem_filter.mp hp
  obtain ⟨hp,hg'⟩ := mem_filter.mp hp
  obtain ⟨hl,hr⟩ := mem_product.mp hp
  apply mem_product.mpr
  refine ⟨mem_filter.mpr ⟨hl,he⟩,mem_filter.mpr ⟨hr,?_⟩⟩
  rw [← hg',← he,twice,Nat.mul_div_cancel_left _ (h.1 _ hl)]

end Trio
end Runner
