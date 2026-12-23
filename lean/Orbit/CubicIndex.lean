import Orbit.FixedEdges

noncomputable section
open Finset
namespace Runner
namespace Trio
open Graphs

def cubicIndex : ℕ := 18+15*start₃

lemma cubicIndex_range : 40 ≤ 26*(cubicIndex:ℝ) ∧ 26*cubicIndex < 2^45 := by
  norm_num [cubicIndex,start₃]

lemma cubic_output {S : Finset ℕ} (hp : Rational.P) (hs : PosSet S) (h : ValGap 3 S)
    (hk : bp (26*(cubicIndex:ℝ)) ≤ bits S.card) : FixedBound S := by
  have he : S.Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn,card_empty,Nat.cast_zero] at hk
    have : bits 0=0 := by simp [bits]
    rw [this] at hk
    exact (bp_pos _).not_ge hk
  intro q hf
  have h0 : 38 ≤ cubicIndex := by norm_num [cubicIndex,start₃]
  have h1 : (cubicIndex:ℝ) = 18+6*(5*start₃/2) := by
    rw [cubicIndex];push_cast;ring
  let G := edgeGraph he hf
  have ep : G.places = (S.card:ℝ) := congrArg Nat.cast (cast_size S)
  have e := graph_sparse (G:=G) hp hs h rfl h1 h0 (ep.symm ▸ hk)
  unfold Graph.density at e
  rw [ep,bp_neg,inv_mul_eq_div] at e
  exact (fixed_edges he hf).trans (not_le.mp e).le

end Trio
end Runner
