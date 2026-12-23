import Orbit.SectorEnvelope
import Orbit.InitialPositions

noncomputable section
open Finset
namespace Runner
namespace Sectors
open Trio

def Level (h j : ℕ) := (h = 3 ∧ start₃ ≤ j) ∨ (h = 4 ∧ start₄ ≤ j)
def extra (h j : ℕ) : ℝ := if h=3 then j/900 else j/24
def columns (h j : ℕ) (x : ℝ) : ℝ := 3*(j+2)*bp (x/h+extra h j)

variable {S P : Finset ℕ} {h Z j : ℕ} {x : ℝ}

lemma Level.active (e : Level h j) : Active h := e.imp And.left And.left
lemma Level.large (e : Level h j) : 14400 ≤ j := by
  rcases e with ⟨_,e⟩|⟨_,e⟩
  · exact le_trans (show 14400 ≤ start₃ by decide) e
  exact e

lemma Level.envelope (e : Level h j) (hp : Primes P) (hn : P.card ≤ 3*j+1) :
    ∑ Q ∈ P.powerset, factor h Q ≤ bp (extra h j) := by
  have hh : ((3*j+1:ℕ):ℝ) ≤ 3*j+1 := by push_cast;rfl
  rcases e with ⟨rfl,hj⟩|⟨rfl,hj⟩
  · refine (euler _ hp hn (r:=2/3) (by norm_num) (by norm_num) (by norm_num [pay])).trans ?_
    rw [extra,if_pos rfl]
    exact cubic_envelope (by exact_mod_cast hj) hh (by positivity)
  refine (euler _ hp hn (r:=1/2) (by norm_num) (by norm_num) (by norm_num [pay])).trans ?_
  rw [extra,if_neg (by decide)]
  exact quartic_envelope (by exact_mod_cast hj) hh (by positivity)

theorem limit (e : Level h j) (H : ValGap h S)
    (hs : PosSet S) (hz : 0 < Z)
    (hb : ∀ i ∈ S, red i Z * red Z i ≤ 2^(3*j+1))
    (hf : ∀ i ∈ S, Funded h x (red i Z) (red Z i)) :
    (S.card:ℝ) ≤ columns h j x := by
  rcases S.eq_empty_or_nonempty with rfl|hne
  · rw [card_empty,Nat.cast_zero,columns]
    exact mul_nonneg (by positivity) (bp_nn _)
  obtain ⟨i,hi⟩ := hne
  have ha := shield_of_mem hi (hs i hi) hz
  have hh := e.envelope ha.1 (shield_bound (hs i hi) hz (hb i hi))
  refine (sector_total ha e.active H hs hz hb hf).trans ?_
  rw [columns,bp_add,← mul_assoc,bp_cast,log_bp]
  refine mul_le_mul (mul_le_mul_of_nonneg_right ?_ (bp_nn _)) hh
    (sum_nonneg fun _ _ => factor_nn ..) (mul_nonneg (by positivity) (bp_nn _))
  apply le_trans (add_le_add_left (mul_le_mul_of_nonneg_left logTwoHi.le
    (show (0:ℝ) ≤ ↑(3*j+1:ℕ) by positivity)) _)
  push_cast
  linarith

end Sectors
end Runner
