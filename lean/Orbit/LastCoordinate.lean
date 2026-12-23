import Orbit.BoxBudget

noncomputable section
open Finset
namespace Runner
namespace Sectors

variable {S I : Finset ℕ} {h j v w : ℕ}

lemma high_count (P₀ : Rational.P) (e : Level h j) (H : ValGap h S) (hs : PosSet S)
    (hv : v ∈ S) (hw : w ∈ S) (sub : I ⊆ S)
    (hW : ∀ z ∈ I, Nonempty (Witness h j v w z))
    (hb : ∀ z ∈ I, ¬ red z (v.gcd w) ≤ 2*(2^j)^2) :
    (I.card:ℝ) ≤ (↑(j+1:ℕ):ℝ)*oneFee h j := by
  have h₀ (z) (hz : z ∈ I) := big_offer e.active H hs hv hw (sub hz)
    (hW z hz).some (not_le.mp (hb z hz))
  choose! f hf h using h₀
  conv_rhs => rw [← card_range (j+1)]
  apply card_equal_groups f _ hf
  intro i hi J hJ he
  have hl : i ≤ j := Nat.le_of_lt_succ (mem_range.mp hi)
  have e₁ := Subset.trans hJ sub
  refine le_trans (price_at P₀ e hl (hs _ hv) (w:=w) (H.sub e₁) (hs.sub e₁) ?_)
    (combine_box hl)
  intro z hz
  rw [← he _ hz]
  exact h _ (hJ hz)

theorem coordinates (P₀ : Rational.P) (e : Level h j) (H : ValGap h S) (hs : PosSet S)
    (hv : v ∈ S) (hw : w ∈ S) (sub : I ⊆ S)
    (hW : ∀ z ∈ I, Nonempty (Witness h j v w z)) :
    (I.card:ℝ) ≤ allFees h j := by
  refine (card_cases (I:=I) (fun z => red z (v.gcd w) ≤ 2*(2^j)^2)
    (fun _ g => direct_count e H hs (hs _ hv) (Subset.trans g sub) (fun _ b => hW _ (g b)))
    (fun _ g => high_count P₀ e H hs hv hw (Subset.trans g sub) (fun _ b => hW _ (g b)))).trans
    (combined_fee h j)

end Sectors
end Runner
