import Orbit.LocalReadings
import Orbit.BandChange

noncomputable section
open Finset
namespace Runner
namespace Rational

def cut (p s : ℕ) (T : ℝ) := min T ((p:ℝ)^(s+1)) / min T ((p:ℝ)^s)

variable {p s a j m : ℕ} {T u w : ℝ}

lemma slot_top (hp : Nat.Prime p) (T : ℝ) :
    T < (p:ℝ)^(⌊T⌋₊+1) := by
  apply (Nat.lt_floor_add_one T).trans
  exact_mod_cast (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hp.two_le (⌊T⌋₊+1)))

lemma cut_ge (hp : Nat.Prime p) (hT : 2 ≤ T) (s : ℕ) : 1 ≤ cut p s T := by
  have h : (1:ℝ) ≤ p := by exact_mod_cast hp.pos
  have h' : 0 < T := by linarith
  have hp' : (0:ℝ) < p := by linarith
  rw [cut,le_div_iff₀ (by positivity),one_mul]
  exact min_le_min le_rfl (pow_le_pow_right₀ h (Nat.le_succ _))

lemma slot_in (hp : Nat.Prime p) (hT : 2 ≤ T)
    (hu : u ∈ Set.Ioo 1 (cut p s T)) : (p:ℝ)^s*u < T := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp.pos
  have ht : 0 < T := by linarith
  have hl := (lt_div_iff₀ (by positivity : 0 < min T ((p:ℝ)^s))).mp hu.2
  have he := hl.trans_le (min_le_left ..)
  rcases le_total ((p:ℝ)^s) T with h|h
  · rw [min_eq_right h,mul_comm] at he;exact he
  rw [min_eq_left h] at he
  exact (he.not_ge (le_mul_of_one_le_left ht.le hu.1.le)).elim

lemma log_slots (hp : Nat.Prime p) (hT : 2 ≤ T) :
    ∑ s ∈ range (⌊T⌋₊+1), Real.log (cut p s T) = Real.log T := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp.pos
  have ht : 0 < T := by linarith
  have he (s : ℕ) : Real.log (cut p s T) =
      Real.log (min T ((p:ℝ)^(s+1))) - Real.log (min T ((p:ℝ)^s)) :=
    Real.log_div (by positivity) (by positivity)
  simp_rw [he]
  rw [sum_range_sub (fun s => Real.log (min T ((p:ℝ)^s))),
    min_eq_left (slot_top hp T).le,pow_zero,min_eq_right (by linarith),
    Real.log_one,sub_zero]

def Reads (p a : ℕ) (T : ℝ) (B : ℤ) (w : ℝ) (f : ℕ → ℕ → ℝ → ℝ) :=
  ∀ s ∈ range (⌊T⌋₊+1), ∀ j ∈ range a,
    Band 1 (cut p s T) (fun u => f s j u / u^2) ∧
    ∀ u ∈ Set.Ioo 1 (cut p s T), Continued p a j B ((p:ℝ)^s*u*w) (f s j u)

def gain (p a : ℕ) (T : ℝ) (f : ℕ → ℕ → ℝ → ℝ) :=
  ∑ s ∈ range (⌊T⌋₊+1), ∑ j ∈ range a,
    avg 1 (cut p s T) (fun u => f s j u / u^2) / (p:ℝ)^s

lemma layer_gain (hp : Nat.Prime p) (hT : 2 ≤ T) (s : ℕ)
    {f : ℝ → ℝ} (hi : Band 1 (cut p s T) (fun u => f u / u^2))
    (hb : ∀ u ∈ Set.Ioo 1 (cut p s T), (p:ℝ)^s*u*w/2 ≤ f u) :
    (w/2)*Real.log (cut p s T) ≤
      avg 1 (cut p s T) (fun u => f u / u^2) / (p:ℝ)^s := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp.pos
  have hc := cut_ge hp hT s
  have he : avg 1 (cut p s T) (fun u => u⁻¹) = Real.log (cut p s T) := by
    rw [avg_eq hc, integral_inv (by rw [Set.uIcc_of_le hc];simp),div_one]
  have hf : Band 1 (cut p s T) (fun u => u⁻¹) := by
    apply Band.bound measurable_inv 1
    intro u hu
    have hu' : 1 ≤ u := hu.1.le
    rw [abs_of_pos (by positivity)]
    exact inv_le_one_of_one_le₀ hu'
  rw [le_div_iff₀ (by positivity),mul_right_comm,← he,← avg_scale]
  apply avg_mono (hf.scale _) hi
  intro u hu
  have hu' : 0 < u := by linarith [hu.1]
  rw [le_div_iff₀ (by positivity)]
  convert hb u hu using 1
  field_simp

variable {B : ℤ} {f : ℕ → ℕ → ℝ → ℝ}

lemma Reads.floor_gain (hf : Reads p a T B w f) (hp : Nat.Prime p) (hT : 2 ≤ T)
    (hw : 0 ≤ w) (hd : (p:ℤ)^m ∣ B) (hg : T*w ≤ (m+1-a:ℕ)*Real.log p) :
    a*(w/2)*Real.log T ≤ gain p a T f := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp.pos
  rw [← log_slots hp hT,mul_sum,gain]
  apply sum_le_sum
  intro s hs
  rw [mul_assoc,← nsmul_eq_mul,← card_range a,← sum_const,card_range]
  apply sum_le_sum
  intro j hj
  refine layer_gain hp hT s (hf s hs j hj).1 fun u hu => ?_
  have hu' : 0 < u := by linarith [hu.1]
  exact ((hf s hs j hj).2 u hu).bound hp (mem_range.mp hj) (by positivity) hd
    ((mul_le_mul_of_nonneg_right (slot_in hp hT hu).le hw).trans hg)

end Rational
end Runner
