import Orbit.SumPermutation

noncomputable section
open Finset
namespace Runner
namespace Trio
open Twelve Slot

variable {t : Cell} {p : ℕ}

lemma Adds.valuation (hh : Adds t) (hg : gcd₃ t=1) (p : ℕ) :
    (ord p t.1=0 ∧ ord p t.2.1=0) ∨
    (ord p t.1=0 ∧ ord p t.2.2=0) ∨ (ord p t.2.1=0 ∧ ord p t.2.2=0) := by
  have h₀ : p.Prime → p ∣ t.1 → p ∣ t.2.1 → p ∣ t.2.2 → False := by
    intro e h₁ h₂ h₃
    have hd : p ∣ gcd₃ t := Nat.dvd_gcd h₁ (Nat.dvd_gcd h₂ h₃)
    exact e.not_dvd_one (hg ▸ hd)
  have h (a : ℕ) (h : ord p a ≠ 0) : p.Prime ∧ p ∣ a :=
    let he := Nat.mem_primeFactors.mp (ord_prime_mem.mp (Nat.pos_of_ne_zero h))
    ⟨he.1,he.2.1⟩
  have h₁ (hx : ord p t.1 ≠ 0) (hy : ord p t.2.1 ≠ 0) : False := by
    obtain ⟨e,ha⟩ := h _ hx
    have hb := (h _ hy).2
    apply h₀ e ha hb
    rcases hh with g|g|g
    · exact (Nat.dvd_add_right hb).mp (g ▸ ha)
    · exact (Nat.dvd_add_right ha).mp (g ▸ hb)
    rw [g];exact dvd_add ha hb
  have h₂ (hx : ord p t.1 ≠ 0) (hz : ord p t.2.2 ≠ 0) : False := by
    obtain ⟨e,ha⟩ := h _ hx
    have hc := (h _ hz).2
    apply h₀ e ha _ hc
    rcases hh with g|g|g
    · exact (Nat.dvd_add_left hc).mp (g ▸ ha)
    · rw [g];exact dvd_add ha hc
    exact (Nat.dvd_add_right ha).mp (g ▸ hc)
  have h₃ (hy : ord p t.2.1 ≠ 0) (hz : ord p t.2.2 ≠ 0) : False := by
    obtain ⟨e,hb⟩ := h _ hy
    have hc := (h _ hz).2
    apply h₀ e _ hb hc
    rcases hh with g|g|g
    · rw [g];exact dvd_add hb hc
    · exact (Nat.dvd_add_left hc).mp (g ▸ hb)
    exact (Nat.dvd_add_left hb).mp (g ▸ hc)
  tauto

lemma defect_one {sx sy sz a b c g m : ℕ} (hx : g+m = sx+a)
    (hy : g=sy+b) (hz : g=sz+c) (hs : sx=0 ∨ sy=0 ∨ sz=0)
    (hxy : sy<sx → sy+4≤sx) (hxz : sz<sx → sz+4≤sx) :
    g + defect m ≤ a+(b+c) := by
  unfold defect
  omega

end Trio
end Runner
