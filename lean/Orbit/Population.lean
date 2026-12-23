import Orbit.Selection

noncomputable section
open Finset
namespace Runner
namespace Trio
open Hue
namespace World

def names (A : World) (s x : ℝ) : Vec := fun a => ∑ i ∈ A.S, A.marked s i a x
def population (A : World) (s x : ℝ) : Vec := fun a => ∑ i ∈ A.S, A.kept s i a x
def raw (A : World) (s : ℝ) : Vec := fun a => ∑ i ∈ A.S, mean (A.marked s i a)
def means (A : World) (s : ℝ) : Vec := fun a => ∑ i ∈ A.S, mean (A.kept s i a)
def singles (A : World) (s : ℝ) := (A.raw s one+A.raw s two)/2
def firstOnly (b : Bool) : Hue := if b then two else one

variable {A : World} {s x : ℝ} {b : Bool} {i : ℕ}

lemma names_read (A : World) (s : ℝ) (a : Hue) :
    Reads (fun t => A.names s t a) (A.raw s a) :=
  Reads.sum (F:=fun i => A.marked s i a) fun _ h => read (marked_ok h s a)

lemma pop_read (A : World) (s : ℝ) (a : Hue) :
    Reads (fun t => A.population s t a) (A.means s a) :=
  Reads.sum (F:=fun i => A.kept s i a) fun _ h => read (kept_ok h s a)

lemma pop_le (A : World) (s x : ℝ) (a : Hue) :
    A.population s x a ≤ A.names s x a := sum_le_sum fun _ _ => kept_le ..

lemma means_le (A : World) (s : ℝ) (a : Hue) :
    A.means s a ≤ A.raw s a :=
  (A.pop_read s a).le (A.names_read s a) (fun x => A.pop_le s x a)

lemma means_nn (A : World) (s : ℝ) (a : Hue) : 0 ≤ A.means s a :=
  (A.pop_read s a).nn fun _ => sum_nonneg fun _ _ => bit_nn _

lemma raw_nn (A : World) (s : ℝ) (a : Hue) : 0 ≤ A.raw s a :=
  (A.means_nn s a).trans (A.means_le s a)

lemma pop_integral (A : World) (s x : ℝ) (a : Hue) :
    ∃ n : ℕ, A.population s x a = n := by
  classical
  exact ⟨_,sum_bit A.S (fun i => A.keep s i x ∧ A.tag s i x a)⟩

lemma seen (A : World) (s : ℝ) (i : ℕ) (x : ℝ) (b : Bool) :
    A.marked s i (firstOnly b) x+A.marked s i both x =
      bit (A.elect s i x ∧ A.witnessAt s i x b) := by
  cases b <;> by_cases p : A.witnessAt s i x false <;> by_cases q : A.witnessAt s i x true <;>
    simp [firstOnly,marked,tag,p,q,bit_off (show ¬False from id)]

lemma seen_kept (A : World) (s : ℝ) (i : ℕ) (x : ℝ) (b : Bool) :
    A.kept s i (firstOnly b) x+A.kept s i both x =
      bit (A.keep s i x ∧ A.witnessAt s i x b) := by
  cases b <;> by_cases p : A.witnessAt s i x false <;> by_cases q : A.witnessAt s i x true <;>
    simp [firstOnly,kept,tag,p,q,bit_off (show ¬False from id)]

lemma pop_eq (A : World) (s x : ℝ) (b : Bool) :
    A.population s x (firstOnly b) + A.population s x both =
      ∑ i ∈ A.S, bit (A.keep s i x ∧ A.witnessAt s i x b) := by
  unfold population
  rw [← sum_add_distrib];exact sum_congr rfl fun _ _ => seen_kept ..

lemma pop_le_hits (A : World) (s x : ℝ) (b : Bool) :
    A.population s x (firstOnly b) + A.population s x both ≤
      ∑ j ∈ A.S, A.view s b j x := by
  classical
  let I := A.S.filter fun i => A.keep s i x ∧ A.witnessAt s i x b
  let J := A.S.filter fun j => A.hit s b j x
  have h (i : ℕ) (hi : i ∈ I) : ∃ j ∈ A.near i, A.hit s b j x := (mem_filter.mp hi).2.2
  choose! w hu hv using h
  have hg : Set.InjOn w ↑I := by
    intro i hi j hj e
    exact disjoint_neighborhoods (mem_filter.mp hi).1 (mem_filter.mp hj).1
      (mem_filter.mp hi).2.1 (mem_filter.mp hj).2.1 (hu i hi) (e.symm ▸ hu j hj)
  have he : I.image w ⊆ J := image_subset_iff.mpr fun i hi =>
    mem_filter.mpr ⟨(near_iff.mp (hu _ hi)).1,hv i hi⟩
  have hh := card_le_card he
  rw [card_image_of_injOn hg] at hh
  rw [pop_eq]
  simp only [view_eq,sum_bit]
  exact Nat.cast_le.mpr hh

lemma names_le (A : World) (s x : ℝ) (b : Bool) :
    A.names s x (firstOnly b) + A.names s x both ≤
      (∑ j ∈ A.S, A.view s b j x) + A.pairs s x := by
  refine le_trans ?_ (add_le_add_right (A.pop_le_hits s x b) (A.pairs s x))
  rw [names,names,← sum_add_distrib,pop_eq,pairs,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [seen]
  by_cases h : A.elect s i x ∧ A.witnessAt s i x b
  · rw [bit_on h]
    by_cases g : A.keep s i x
    · rw [bit_on (And.intro g h.2)]
      exact le_add_of_nonneg_right (conflicts_nn ..)
    exact le_add_of_nonneg_of_le (bit_nn _) (dropped h.1 g)
  rw [bit_off h]
  exact add_nonneg (bit_nn _) (conflicts_nn ..)

lemma raw_bound (A : World) (s : ℝ) (b : Bool) :
    A.raw s (firstOnly b) + A.raw s both ≤ level + collision := by
  have h1 := Reads.sum (I:=A.S) (F:=A.view s b) fun i _ => read (A.view_ok s b i)
  refine (((A.names_read s (firstOnly b)).add (A.names_read s both)).le
    (h1.add (A.pairs_read s)) (fun x => A.names_le s x b)).trans
    (add_le_add ?_ (A.collision_bound s))
  refine (sum_le_sum fun i hi => view_mass hi s b).trans ?_
  rw [sum_const,nsmul_eq_mul,A.size,mul_div_cancel₀ _ A.kpos.ne']

end World
end Trio
end Runner
