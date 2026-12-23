import Orbit.PackingPrice
import Orbit.TinyAlphabet

noncomputable section
open Finset
namespace Runner
namespace Sectors
open Trio

variable {S : Finset ℕ} {I : Finset Cell} {j : ℕ}

def tiny (j : ℕ) (u : Cell) := ∃ q, Plot.Valid (smallBox j) u q

lemma tiny_price (hp : I ⊆ project S) (h : ∀ u ∈ I, tiny j u) :
    (I.card:ℝ) ≤ (S.card:ℝ)^2 * bp (6+35*j/36) := by
  refine (Plot.alphabet_price hp h (one_le_bp (by positivity)) (small_card j)).trans_eq ?_
  rw [bp_pow,bp_add 6,show bp 6=64 by norm_num [bp]]
  push_cast
  rw [show 35*(j:ℝ)/288*8=35*j/36 by ring]

end Sectors
end Runner
