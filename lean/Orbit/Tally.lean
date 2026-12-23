import Orbit.Exclusive
import Orbit.MotionError

noncomputable section
open Finset
namespace Runner
open Mark

def tally (S : Finset ℕ) (f : Panel) (I : Schedule) (i : Mark) :=
  single S (moving f I i)
def IntegralCounts (n : Mark → ℝ) := ∀ i, ∃ m : ℕ, n i = (m:ℝ)
def shortDeck (S : Finset ℕ) (I : Schedule) := ∀ v ∈ S, (I v).len ≤ 1/16

variable {D : ℕ} {S : Finset ℕ} {f : Panel} {I : Schedule} {k M T Z η e : ℝ}
    {z z' : Slot} {p : Sample}

lemma Setup.short (U : Setup D S k M η T Z e) (L : Layout D S k M f I) :
    shortDeck S I := by
  intro v h
  have hu := L.fit v h
  have hl := hu.small (U.hs v h) U.mpos U.hk
  obtain ⟨a,b⟩ := hu
  rw [neg_div] at a
  unfold Tile.len
  linarith

lemma moving_tick (f : Panel) (I : Schedule) (i : Mark) (z : Slot) (p : Sample) :
    moving f I i z p = light f z * (I z.1).tick p.1 (p.2-center z) i := by
  unfold moving flash patchAt Tile.tick
  rw [show p.2+markTime i*p.1-center z=p.2-center z+markTime i*p.1 by ring]

lemma tally_tame (S : Finset ℕ) (f : Panel) (I : Schedule) (i : Mark) :
    Tame (tally S f I i) := (moving_readable S f I i).single_tame

lemma Layout.moving_bit (L : Layout D S k M f I)
    (hz : z ∈ slots S) (p : Sample) (i : Mark) :
    moving f I i z p = 0 ∨ moving f I i z p = 1 := by
  rw [moving_tick]
  rcases L.binary z hz with h|h
  · exact .inl (by rw [h,zero_mul])
  rw [h,one_mul]
  exact Tile.tick_bit ..

lemma Layout.tallies (L : Layout D S k M f I) (p : Sample) :
    IntegralCounts (fun i => tally S f I i p) := by
  classical
  intro i
  refine ⟨((slots S).filter (fun z => moving f I i z p = 1)).card,?_⟩
  have h (z) (hz : z ∈ slots S) : moving f I i z p = bit (moving f I i z p = 1) := by
    rcases L.moving_bit hz p i with g|g
    · simp [g,bit]
    rw [bit_on g];exact g
  exact (sum_congr rfl h).trans (sum_bit ..)

lemma Layout.exclusive (L : Layout D S k M f I) (H : Step η T) (hs : shortDeck S I)
    (hz : z ∈ slots S) (hp : p.1 ∈ Set.Ioo T (stopAt η T)) :
    ∑ i ∈ six, moving f I i z p ≤ 1 := by
  simp_rw [moving_tick]
  rw [← mul_sum]
  have h := hs _ (mem_slots.mp hz).1
  have he := Tile.tick_total (H.pos.trans hp.1).le
    (show (I z.1).len+2*p.1 ≤ 1 by linarith [hp.2,H.double,H.cap]) (p.2-center z)
  rcases L.binary z hz with g|g
  · rw [g,zero_mul];norm_num
  rw [g,one_mul];exact he

lemma Layout.diagonal (L : Layout D S k M f I) (H : Step η T) (hs : shortDeck S I)
    (hz : z ∈ slots S) (hw : z' ∈ slots S) (hp : p.1 ∈ Set.Ioo T (stopAt η T))
    (i j : Mark) :
    bit (center z ≠ center z') * (moving f I i z p * moving f I j z' p) =
      moving f I i z p * moving f I j z' p -
        (if z=z' then bit (i=j)*moving f I i z p else 0) := by
  by_cases h : z = z'
  · subst z'
    rw [bit_off (not_not.mpr rfl),zero_mul,if_pos rfl]
    by_cases he : i=j
    · subst j
      rcases L.moving_bit hz p i with g|g <;> simp [g,bit]
    rw [bit_off he,zero_mul,sub_zero]
    rcases L.moving_bit hz p i with g|g
    · rw [g,zero_mul]
    rcases L.moving_bit hz p j with h|h
    · rw [h,mul_zero]
    have hi := L.exclusive H hs hz hp
    have hg : ({i,j} : Finset Mark) ⊆ six := fun x _ => in_six x
    have ht : ∑ y ∈ ({i,j} : Finset Mark), moving f I y z p ≤ 1 :=
      le_trans (sum_le_sum_of_subset_of_nonneg hg (fun y _ _ =>
        by rcases L.moving_bit hz p y with u|u <;> norm_num [u])) hi
    rw [sum_pair he,g,h] at ht
    linarith
  rw [if_neg h,sub_zero]
  by_cases he : center z ≠ center z'
  · rw [bit_on he,one_mul]
  rcases L.binary z hz with u|u
  · rw [moving_tick,u,zero_mul,zero_mul,mul_zero]
  rcases L.binary z' hw with w|w
  · rw [moving_tick _ _ j,w,zero_mul,mul_zero,mul_zero]
  exact (h (L.unique z hz z' hw u w (not_not.mp he))).elim

lemma Layout.factorial (L : Layout D S k M f I) (H : Step η T) (hs : shortDeck S I)
    (hp : p.1 ∈ Set.Ioo T (stopAt η T)) (i j : Mark) :
    distinctProd S (moving f I i) (moving f I j) p =
      tally S f I i p * tally S f I j p - bit (i=j)*tally S f I i p := by
  unfold tally single
  rw [sum_mul_sum,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun z hz => ?_
  rw [sum_congr rfl (fun w hw => L.diagonal H hs hz hw hp i j),sum_sub_distrib,
    sum_ite_eq _ z (fun _ => _),if_pos hz]

end Runner
