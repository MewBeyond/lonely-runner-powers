import Orbit.PathDifferences

noncomputable section
open Finset
namespace Runner
namespace Graphs
open scoped Pointwise

variable {S : Finset ℤ} {M : ℝ}

def More (S : Finset ℤ) (n : ℕ) := n • S
def diffs (S : Finset ℤ) (m n : ℕ) := More S m - More S n
def Controlled (S : Finset ℤ) (M : ℝ) :=
  S.Nonempty ∧ ((S-S).card:ℝ) ≤ M*S.card

lemma Controlled.growth (hc : Controlled S M) (m n : ℕ) :
    ((diffs S m n).card:ℝ) ≤ M^(m+n)*S.card := by
  have h := pluennecke_ruzsa_inequality_nsmul_sub_nsmul_sub hc.1 S m n
  have hr := NNRat.cast_le (K:=ℝ) |>.mpr h
  simp only [NNRat.cast_natCast,NNRat.cast_mul,NNRat.cast_pow,NNRat.cast_div] at hr
  have hp : (0:ℝ) < S.card := Nat.cast_pos.mpr (card_pos.mpr hc.1)
  exact hr.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hp).mpr hc.2) _) hp.le)

lemma Graph.extract {G : Graph} {δ : ℝ} (hd : 0 < δ) (he : G.density δ)
    (hm : M*δ^6=2^18) :
    ∃ S ⊆ G.S, δ*G.places/4 ≤ (S.card:ℝ) ∧ Controlled S M := by
  obtain ⟨A,S,h⟩ := Graph.core_exists hd he
  refine ⟨S,h.subset,h.size,h.nonempty,?_⟩
  apply le_of_mul_le_mul_right _ (pow_pos hd 6)
  exact h.doubling.trans_eq (by rw [← hm];ring)

lemma subset_diffs (hs : S.Nonempty) {m n : ℕ} (hm : m ≤ n) :
    diffs S m m ⊆ diffs S n n := by
  intro d hd
  obtain ⟨x,hx,y,hy,e⟩ := mem_sub.mp hd
  have h : ((n-m) • S).Nonempty := hs.nsmul
  obtain ⟨z,hz⟩ := h
  have g {a : ℤ} (ha : a ∈ More S m) : a+z ∈ More S n := by
    have he : More S n = More S m + (n-m) • S := by
      rw [More,More,← add_smul,Nat.add_sub_of_le hm]
    rw [he];exact mem_add.mpr ⟨a,ha,z,hz,rfl⟩
  exact mem_sub.mpr ⟨_,g hx,_,g hy,by linarith⟩

lemma big_diff (hs : S.Nonempty) : S.card ≤ (diffs S 6 6).card := by
  have hh : S-S ⊆ diffs S 6 6 := by
    simpa [diffs,More] using subset_diffs hs (by decide : 1 ≤ (6:ℕ))
  exact (card_le_card_sub_right hs).trans (card_le_card hh)

end Graphs
end Runner
