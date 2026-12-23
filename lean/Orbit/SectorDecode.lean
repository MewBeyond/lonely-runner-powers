import Orbit.SectorSigns

noncomputable section
open Finset
namespace Runner
namespace Sectors

variable {h Z i j p t a b : ℕ} {S : Finset ℕ}

lemma cut_strict (hh : Active h) (hd : 2*t ≤ a) (he : a+h ≤ b) :
    cut h t a < cut h t b := by
  unfold cut; rcases hh with rfl|rfl <;> omega

lemma decode (hh : Active h) (H : ValGap h S) (hi : i ∈ S) (hj : j ∈ S)
    (e : bit h S Z i p = bit h S Z j p)
    (up : cut h (bit h S Z i p) (ord p i-ord p Z) =
          cut h (bit h S Z j p) (ord p j-ord p Z))
    (down : cut h (bit h S Z i p) (ord p Z-ord p i) =
            cut h (bit h S Z j p) (ord p Z-ord p j)) :
    ord p j ≤ ord p i := by
  by_contra! lt
  have sep := H.sep hi hj p lt
  have low := bit_bound H hi p Z
  have high := bit_bound H hj p Z
  have three := hh.ge
  rcases le_or_gt (ord p Z) (ord p i) with g|g
  · rw [← e] at up
    apply (cut_strict hh _ _).ne up
    · by_cases z : bit h S Z i p=0
      · rw [z];omega
      have := low z
      omega
    omega
  rw [e] at down
  rcases le_or_gt (ord p j) (ord p Z) with f|f
  · apply (cut_strict hh _ _).ne down.symm
    · by_cases z : bit h S Z j p=0
      · rw [z];omega
      have := high z
      omega
    omega
  have hn : ¬ isolated S Z p := fun h₀ => mark_change g f h₀ e
  have hz := zero_gap H hi hn g
  have h₀ : bit h S Z j p=0 := if_neg fun a => hn a.1
  rw [h₀] at down
  exact (cut_strict hh (by omega) (by omega)).ne down.symm

end Sectors
end Runner
