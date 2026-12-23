import Orbit.SparseFrequencies

noncomputable section
open Finset
namespace Runner
open Filter

/-- The little-oh condition, uniform in the dilation, for each fixed length factor. -/
def Thin (V : ℕ → Finset ℕ) : Prop :=
  ∀ C : ℝ, 1 ≤ C → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ k : ℕ in atTop, FewMultiples k C ε (V k)

variable {D : ℕ} {M : ℝ} {V : ℕ → Finset ℕ}

lemma eventual_nat_bound (A : ℝ) : ∀ᶠ k : ℕ in atTop, A ≤ (k:ℝ) := by
  obtain ⟨n,hn⟩ := exists_nat_gt A
  exact (eventually_ge_atTop n).mono fun _ h => hn.le.trans (Nat.cast_le.mpr h)

theorem sparse_uniform (hd : 0 < D) (hm : 0 < M) (ht : Thin V) :
    ∀ᶠ k : ℕ in atTop, ∀ (c : ℕ → ℝ) (μ : ℝ), (V k).card ≤ k → PosSet (V k) →
      Lattice D (V k) c → 0 < μ → μ ≤ M → μ*(V k).card/k ≤ 1508/1000 →
        1/10000000000 < survival k (V k) c μ := by
  obtain ⟨C,hC,ε,hε,h⟩ := sparse_finite hd hm
  filter_upwards [ht C hC ε hε,eventual_nat_bound (32*labelBudget D M)] with k h1 h2
  exact fun _ _ hn hs hc hμ hu hb => h h2 (Nat.cast_le.mpr hn) hs hc hμ hu hb h1

/-- Sparse multiples with bounded normalized width and varying lattice phases. -/
theorem sparse_survival (hd : 0 < D) (hm : 0 < M) (ht : Thin V)
    (c : ℕ → ℕ → ℝ) (μ : ℕ → ℝ)
    (H : ∀ᶠ k : ℕ in atTop, (V k).card ≤ k ∧ PosSet (V k) ∧ Lattice D (V k) (c k) ∧
      0 < μ k ∧ μ k ≤ M ∧ μ k*(V k).card/k ≤ 1508/1000) :
    1/10000000000 ≤ liminf (fun k : ℕ => survival k (V k) (c k) (μ k)) atTop := by
  refine le_liminf_of_le (isCoboundedUnder_ge_of_le _ fun _ => surv_le ..) ?_
  filter_upwards [sparse_uniform hd hm ht,H] with k g h
  obtain ⟨hn,hs,hc,h0,hu,hb⟩ := h
  exact (g _ _ hn hs hc h0 hu hb).le

end Runner
