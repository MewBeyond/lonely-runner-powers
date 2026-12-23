import Orbit.RunCount
import Orbit.PopularProgression

noncomputable section
open Finset
namespace Runner
namespace Graphs

variable {m : ℕ} {S : Finset ℕ}

lemma run_budget (hm : 38 ≤ m) :
    bp m^5*(2^27*((lengthIndex m:ℝ)+2)^2*bp (2*↑(lengthIndex m)/3)) <
      (length m:ℝ) := by
  have ht : (38:ℝ) ≤ m := by exact_mod_cast hm
  have hs : (m:ℝ) ≤ bp m := by
    rw [bp_nat];exact_mod_cast Nat.lt_two_pow_self.le
  have hz : (lengthIndex m:ℝ)+2 ≤ bp (5+m) := by
    rw [bp_add,show bp 5=32 by norm_num [bp],lengthIndex];push_cast;linarith only [hs,ht]
  have h₁ := pow_le_pow_left₀ (by positivity) hz 2
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h₁ (show (0:ℝ)≤2^27 by positivity)) (bp_nn _))
    (pow_nonneg (bp_nn m) 5)) ?_
  rw [length,bp_cast,show (2:ℝ)^27=bp 27 by norm_num [bp],bp_pow,bp_pow,
    ← bp_add,← bp_add,← bp_add,bp_lt,lengthIndex]
  push_cast;linarith

theorem graph_sparse {G : Graph} {f : ℝ} (hp : Rational.P)
    (hs : PosSet S) (h : ValGap 3 S) (hg : G.S = castSet S)
    (hm : m = 18+6*f) (hb : 38 ≤ m) (hk : bp (26*(m:ℝ)) ≤ bits G.places) :
    ¬ G.density (bp (-f)) := by
  intro he
  obtain ⟨b,d,hb',hd⟩ := Graph.progression hm hb hk he
  rw [hg] at hd
  have hne : (inAP (castSet S) (length m) b d).Nonempty := by
    by_contra hu
    rw [Finset.not_nonempty_iff_eq_empty.mp hu,card_empty,Nat.cast_zero,mul_zero] at hd
    have : (0:ℝ)<length m := by rw [length,bp_cast];exact bp_pos _
    exact this.not_ge hd
  obtain ⟨R⟩ := normalized_run h hs hb' hne
  have e := Run.count_all hp (u:=lengthIndex m) R
  exact (run_budget hb).not_ge
    (hd.trans (mul_le_mul_of_nonneg_left e (pow_nonneg (bp_nn m) _)))

end Graphs
end Runner
