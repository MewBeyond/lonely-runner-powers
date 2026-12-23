import Orbit.Gaps

noncomputable section
open Finset
namespace Runner
open Filter

theorem gap_thin {V : ℕ → Finset ℕ}
    (H : ∀ᶠ k : ℕ in atTop, PosSet (V k) ∧ ValGap 2 (V k)) : Thin V := by
  intro C _ ε he
  filter_upwards [H,eventual_nat_bound (C/ε^2)] with k h hk
  exact h.2.few h.1 (Nat.cast_nonneg _) he hk

theorem gap_two_survival {D : ℕ} {M : ℝ} (hd : 0 < D) (hm : 0 < M) :
    ∀ᶠ k : ℕ in atTop, ∀ (S : Finset ℕ) (c : ℕ → ℝ) (μ : ℝ),
      S.card ≤ k → PosSet S → ValGap 2 S → Lattice D S c →
      0 < μ → μ ≤ M → μ*S.card/k ≤ 1508/1000 →
        1/10000000000 < survival k S c μ := by
  obtain ⟨C,_,ε,hε,h⟩ := sparse_finite hd hm
  filter_upwards [eventual_nat_bound (C/ε^2),eventual_nat_bound (32*labelBudget D M)]
    with k h1 h2
  intro S c μ hn hs hG hc hμ hu hb
  exact h h2 (Nat.cast_le.mpr hn) hs hc hμ hu hb (hG.few hs (Nat.cast_nonneg _) hε h1)

theorem gap_two :
    ∀ᶠ k : ℕ in atTop, ∀ S : Finset ℕ,
      S.card = k → PosSet S → ValGap 2 S →
        1/10000000000 < survival k S 0 (1508/1000) ∧ 754/1000 < k*ML S := by
  filter_upwards [gap_two_survival (D:=1) (by norm_num) (M:=1508/1000) (by norm_num),
    eventually_ge_atTop 1] with k h hk
  intro S hn hs hg
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have H := h S 0 (1508/1000) hn.le hs hg (zero_lattice 1 _) (by norm_num) le_rfl
    (by rw [hn,mul_div_cancel_right₀ _ hk'.ne'])
  have he : S.Nonempty := card_pos.mp (by omega)
  have h1 := ML_of_survival he hk' (lt_trans (by norm_num) H)
  exact ⟨H,by linarith⟩

theorem square_speeds :
    ∀ᶠ k : ℕ in atTop, ∀ S : Finset ℕ,
      S.card = k → PosSet S → Powers 2 S →
        1/10000000000 < survival k S 0 (1508/1000) ∧ 754/1000 < k*ML S :=
  gap_two.mono fun _ h _ hn hs hg => h _ hn hs hg.gap

end Runner
