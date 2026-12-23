import Orbit.Radius
import Orbit.Deletion

noncomputable section
open Finset
namespace Runner
variable {D : ℕ} {S : Finset ℕ} {c : ℕ → ℝ} {k M Z e μ : ℝ}

lemma sparse_pairs (hd : 0 < D) (hs : PosSet S) (hc : Lattice D S c)
    (hn : (S.card:ℝ) ≤ k) (hk : 32*M ≤ k) (hM : 1 ≤ M)
    (hμ : 0 < μ) (hD : D*μ ≤ M) (hb : μ*S.card/k ≤ 1508/1000)
    (hz : 10^14 ≤ Z) (hr : Few k Z e S) (hE : errorSum D M tinyStep Z e ≤ tinyStep)
    (he : μ^2*D*e ≤ 1/10^12) :
    2/10000000000 < survival k S c μ := by
  have hk' : 0 < k := by linarith
  rcases lt_or_ge (μ*S.card/k) (908/1000) with h|h
  · linarith only [h,trivial_survival hs hk' hμ c]
  have hμ' : 9/10 ≤ μ := by
    have h1 : μ*S.card/k ≤ μ := (div_le_iff₀ hk').mpr (by gcongr)
    linarith
  have h2 : μ*stretch ≤ k := by
    have hd' : (1:ℝ) ≤ D := by exact_mod_cast hd
    unfold stretch
    linarith only [le_mul_of_one_le_left hμ.le hd',hD,hk,hμ]
  have hg : 908/1000/μ ≤ S.card/k := by
    rw [div_le_iff₀ hμ,mul_comm]
    rwa [mul_div_assoc] at h
  obtain ⟨a,ha,heq⟩ := flow_target k hs (by positivity) hg
  have hW : μ*flow k a S = 908/1000 := by rw [heq,mul_div_cancel₀ _ hμ.ne']
  exact short_cover hc hd hs ha hz hμ' h2 hb hr he hW.le (core_layout hc hs hd
    hn hk hM hμ hD ha (by linarith) hr hE (by linarith))

def labelBudget (D : ℕ) (M : ℝ) := max 1 ((D:ℝ)*M)

/-- A finitary uniform version. Its constants do not depend on the speeds or phases. -/
theorem sparse_finite (hd : 0 < D) (hm : 0 < M) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ {k : ℝ} {S : Finset ℕ} {c : ℕ → ℝ} {μ : ℝ},
      32*labelBudget D M ≤ k → (S.card:ℝ) ≤ k → PosSet S → Lattice D S c →
      0 < μ → μ ≤ M → μ*S.card/k ≤ 1508/1000 →
      FewMultiples k C ε S → 1/10000000000 < survival k S c μ := by
  have hM : 1 ≤ labelBudget D M := le_max_left ..
  obtain ⟨Z,e,hz,hZ,he,hB,hE⟩ := choose_tolerance (zero_lt_one.trans_le hM)
    tinyStep_pos D tinyStep_pos (10^14) ((1/10^12)/(M^2*D)) (by positivity)
  obtain ⟨C,hC,ε,hε,H⟩ := reduce_pairs (zero_lt_one.trans_le hz) he
    (show (0:ℝ) < 1/10000000000 by norm_num) hd hm
  refine ⟨C,hC,ε,hε,?_⟩
  intro k S c μ hk hn hs hc hμ hμ' hb hf
  have hk' : 0 < k := by linarith
  obtain ⟨R,hR,hr,hl⟩ := H hk' hn hs hc hμ hμ' hf
  have h1 : (R.card:ℝ) ≤ S.card := Nat.cast_le.mpr (card_le_card hR)
  have h2 : D*μ ≤ labelBudget D M :=
    (mul_le_mul_of_nonneg_left hμ' (Nat.cast_nonneg _)).trans (le_max_right ..)
  have h3 : μ*R.card/k ≤ 1508/1000 :=
    le_trans (by gcongr : μ*R.card/k ≤ μ*S.card/k) hb
  have h4 : μ^2*D*e ≤ 1/10^12 := by
    rw [le_div_iff₀ (by positivity)] at hB
    apply le_trans _ hB
    rw [mul_comm e]
    gcongr
  have g := sparse_pairs hd (fun u hu => hs u (hR hu))
    (fun u hu => hc u (hR hu)) (h1.trans hn) hk hM hμ h2 h3 hZ hr hE h4
  linarith only [g,hl]

end Runner
