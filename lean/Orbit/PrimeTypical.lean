import Orbit.PrimeSpread

noncomputable section
open Finset
namespace Runner
def residual (P : Finset ℕ) (b : ℕ) := P.filter (fun p => ¬ p ∣ b)
def quiet (P : Finset ℕ) (b n : ℕ) := b ∣ n ∧ ¬rich P n
instance (P : Finset ℕ) (b n : ℕ) : Decidable (quiet P b n) := by
  unfold quiet;infer_instance

variable {P : Finset ℕ} {b N : ℕ}

lemma mark_split (hp : Primes P) (b u : ℕ) :
    marks P (b*u) = marks P b + marks (residual P b) u := by
  unfold marks residual
  rw [sum_filter,← sum_add_distrib]
  refine sum_congr rfl fun p h => ?_
  rw [(hp p h).dvd_mul]
  by_cases g : p ∣ b <;> simp [g,bit]

lemma residual_bounds (hp : Primes P) (b : ℕ) :
    invMass P - marks P b / 2 ≤ invMass (residual P b) ∧
    invMass (residual P b) ≤ invMass P := by
  constructor
  · unfold invMass marks residual
    rw [sum_filter,Finset.sum_div,← sum_sub_distrib]
    refine sum_le_sum fun p h => ?_
    have ht : (2:ℝ) ≤ p := by exact_mod_cast (hp p h).two_le
    by_cases h1 : p ∣ b
    · simp only [h1,not_true_eq_false,ite_false,bit_on,sub_nonpos]
      exact one_div_le_one_div_of_le (by norm_num) ht
    simp [h1,bit]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun _ _ _ => by positivity

lemma typical_count (hp : Primes P) (hd : ∀ p ∈ P, p ∣ N) (hj : 0 < invMass P)
    (hb : 0 < b) (h : b ∣ N) (ht : ¬ atypical P b) :
    (((range N).filter (quiet P b)).card:ℝ) ≤ 64*(N:ℝ)/b/invMass P := by
  let S := (range N).filter (quiet P b)
  let T := S.image (fun n => n/b)
  have hi : Set.InjOn (fun n => n/b) ↑S := by
    intro n hn m hm g
    have e : b ∣ n := (mem_filter.mp hn).2.1
    have f : b ∣ m := (mem_filter.mp hm).2.1
    exact (Nat.mul_div_cancel' e).symm.trans
      ((congrArg (fun a => b*a) g).trans (Nat.mul_div_cancel' f))
  have hc : T.card = S.card := card_image_of_injOn hi
  have hs : T ⊆ range (N/b) := by
    intro u hu
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hu
    obtain ⟨hn',h1,-⟩ := mem_filter.mp hn
    exact mem_range.mpr ((Nat.div_lt_div_right hb.ne' h1 h).mpr (mem_range.mp hn'))
  have hd' : ∀ p ∈ residual P b, p ∣ N/b := by
    intro p g
    obtain ⟨h1,h2⟩ := mem_filter.mp g
    exact Nat.dvd_div_of_mul_dvd (((hp p h1).coprime_iff_not_dvd.mpr h2).symm.mul_dvd_of_dvd_of_dvd
      h (hd p h1))
  obtain ⟨hl,hu⟩ := residual_bounds hp b
  have hu' : (2:ℝ) * marks P b ≥ invMass P := by
    unfold atypical at ht
    linarith
  have H := mark_count (fun p g => hp p (mem_filter.mp g).1) hd' hj hu hs
  change (S.card:ℝ) ≤ _
  rw [← hc,mul_div_assoc,← Nat.cast_div h (by positivity)]
  refine H fun u g => ?_
  obtain ⟨n,hn,rfl⟩ := mem_image.mp g
  apply le_trans _ (neg_le_abs _)
  have hq := (mem_filter.mp hn).2
  have hr : marks P n < 9*invMass P/8 := lt_of_not_ge hq.2
  have hx := mark_split hp b (n/b)
  rw [Nat.mul_div_cancel' hq.1] at hx
  linarith!

end Runner
