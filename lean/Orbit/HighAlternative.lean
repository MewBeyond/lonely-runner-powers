import Orbit.PowerSpeeds
import Orbit.Metric

noncomputable section
open Finset
namespace Runner
/-- Stronger than the high alternative of the amended spectrum. -/
def HighAlternative (k : ℕ) (S : Finset ℕ) :=
  13/(12*(k:ℝ)) < ML S ∧ 1/(k:ℝ) < ML S ∧ 1/((k:ℝ)+1) < ML S

variable {k h : ℕ} {S : Finset ℕ}

theorem high_of_survival (hk : 0 < k) (hn : S.card=k)
    (h : 1/1000 < survival k S 0 (13/6)) : HighAlternative k S := by
  have hk' : (0:ℝ)<k := Nat.cast_pos.mpr hk
  have hg := ML_of_survival (S:=S) (card_pos.mp (hn.symm ▸ hk)) hk'
    (lt_trans (by norm_num) h)
  have hw : 1/(k:ℝ) < ML S := (div_lt_iff₀ hk').mpr (by linarith only [hg])
  exact ⟨(div_lt_iff₀ (by positivity : (0:ℝ)<12*k)).mpr (by linarith only [hg]),
    hw,lt_trans (one_div_lt_one_div_of_lt hk' (by linarith)) hw⟩

lemma tower_pos (n : ℕ) : 0 < tower n := pow_pos (by decide) _
lemma cubic_pos : 0 < cubicThreshold := tower_pos _
lemma quartic_pos : 0 < quarticThreshold := pow_pos (by decide) _

theorem cubic_high (hp : Rational.PInput) (ht : cubicThreshold ≤ k)
    (hn : S.card=k) (hs : PosSet S) (H : ValGap 3 S) :
    HighAlternative k S :=
  high_of_survival (cubic_pos.trans_le ht) hn (cubic_survival hp ht hn hs H 0)

theorem quartic_high (hp : Rational.PInput) (ho : Twelve.OInput) (ht : quarticThreshold ≤ k)
    (hn : S.card=k) (hs : PosSet S) (H : ValGap 4 S) :
    HighAlternative k S :=
  high_of_survival (quartic_pos.trans_le ht) hn (quartic_survival hp ho ht hn hs H 0)

theorem cubes_high (hp : Rational.PInput) (ht : cubicThreshold ≤ k)
    (hn : S.card=k) (hs : PosSet S) (H : Powers 3 S) :
    HighAlternative k S :=
  cubic_high hp ht hn hs H.gap

theorem powers_high (hp : Rational.PInput) (ho : Twelve.OInput) (ht : quarticThreshold ≤ k)
    (hn : S.card=k) (hs : PosSet S) (hh : 4 ≤ h) (H : Powers h S) :
    HighAlternative k S :=
  quartic_high hp ho ht hn hs (H.gap.weaken hh)

end Runner
