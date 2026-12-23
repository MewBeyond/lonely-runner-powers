import Orbit.DyadicSums
import Orbit.CubicHeight

noncomputable section
open Finset
namespace Runner
namespace Trio

def account (I : Finset ℕ) (s : ℕ → Finset Cell) (b : ℕ → ℝ) (u : Cell) :=
  ∑ i ∈ I, if u ∈ s i then bp (b i) else 0

variable {I : Finset ℕ} {s : ℕ → Finset Cell} {b m : ℕ → ℝ} {u : Cell} {i : ℕ}

lemma account_nn (I : Finset ℕ) (s : ℕ → Finset Cell) (b : ℕ → ℝ) (u : Cell) :
    0 ≤ account I s b u :=
  sum_nonneg fun _ _ => by split; exact bp_nn _; exact le_rfl

lemma charged (hi : i ∈ I) (h : u ∈ s i) : bp (b i) ≤ account I s b u :=
  (if_pos (e:=(0:ℝ)) (t:=bp (b i)) h).symm.trans_le (single_le_sum (f:=fun j =>
    if u ∈ s j then bp (b j) else 0) (fun _ _ => by dsimp only;split;exact bp_nn _;exact le_rfl) hi)

lemma charge_total (S : Finset Cell) (b : ℕ → ℝ) (h : ∀ i ∈ I, ((s i).card:ℝ) ≤ bp (m i)) :
    ∑ u ∈ S, account I s b u ≤ ∑ i ∈ I, bp (b i + m i) := by
  unfold account;rw [sum_comm]
  refine sum_le_sum fun i hi => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul,bp_add,mul_comm]
  have he := card_le_card (show S.filter (· ∈ s i) ⊆ s i from fun _ g => (mem_filter.mp g).2)
  exact mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr he).trans (h i hi)) (bp_nn _)

def expanse (S : Finset ℕ) := range ((project S).sup span₃+1)
def bigSet (S : Finset ℕ) (t : ℝ) (i : ℕ) := shortSet S (bp (t/10+i+1))
def largePrice (t : ℝ) (κ i : ℕ) := 5+2*(κ+t)-(t/10+i)
def bill (S : Finset ℕ) (t : ℝ) (κ : ℕ) := account (expanse S) (bigSet S t) (largePrice t κ)

variable {S : Finset ℕ} {t : ℝ} {K κ : ℕ}

lemma dyadic_span (ht : 0≤t) (hu : u ∈ project S) (h : bp (t/10)<span₃ u) :
    ∃ i ∈ expanse S, u ∈ bigSet S t i ∧ bp (t/10+i) ≤ span₃ u := by
  have h0 : (span₃ u:ℝ) ≤ bp (t/10+span₃ u+1) := by
    have hh : (span₃ u:ℝ) ≤ bp (span₃ u) := by rw [bp_nat]; exact_mod_cast Nat.lt_two_pow_self.le
    exact hh.trans (bp_mono (by linarith))
  have e : ∃ i : ℕ, (span₃ u:ℝ) ≤ bp (t/10+i+1) := ⟨_,h0⟩
  have hs := Nat.find_min' e h0
  refine ⟨Nat.find e,mem_range.mpr (Nat.lt_succ_iff.mpr (hs.trans (le_sup hu))),
    short_iff.mpr ⟨hu,Nat.find_spec e⟩,?_⟩
  by_cases hg : Nat.find e=0
  · rw [hg,Nat.cast_zero,add_zero];exact h.le
  have hp := Nat.find_min e (show Nat.find e-1<Nat.find e by omega)
  rw [Nat.cast_sub (by omega : 1≤Nat.find e),Nat.cast_one,add_assoc,sub_add_cancel] at hp
  exact (lt_of_not_ge hp).le

lemma pay_lattice (ht : 0≤t) (hu : u ∈ project S) (h : bp (t/10)<span₃ u)
    (hk : (K:ℝ)=bp (κ+t)) :
    18*(K:ℝ)^2/span₃ u ≤ bill S t κ u := by
  obtain ⟨i,hi,hj,hg⟩ := dyadic_span ht hu h
  refine le_trans ?_ (charged (b:=largePrice t κ) hi hj)
  rw [hk,largePrice]
  have he := bp_multiply (by norm_num : (0:ℝ) ≤ 18)
    (show 18 ≤ bp 5 by norm_num [bp]) (bp_pow (κ+t) 2).le
  exact (bp_scale he hg).trans_eq (by push_cast; congr 1; ring)

end Trio
end Runner
