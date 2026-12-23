import Orbit.Coordinates

noncomputable section
open Finset
namespace Runner

def bit (P : Prop) : ℝ := by classical exact if P then 1 else 0

variable {P Q : Prop} {a b p v u : ℕ} {j : ℤ}

lemma bit_on (h : P) : bit P = 1 := by simp [bit,h]
lemma bit_off (h : ¬ P) : bit P = 0 := by simp [bit,h]
lemma bit_cases (P : Prop) : bit P = 0 ∨ bit P = 1 := by
  by_cases h : P
  · exact .inr (bit_on h)
  exact .inl (bit_off h)
lemma bit_nn (P : Prop) : 0 ≤ bit P := by rcases bit_cases P with h|h <;> norm_num [h]
lemma bit_le (P : Prop) : bit P ≤ 1 := by rcases bit_cases P with h|h <;> norm_num [h]
lemma bit_and (P Q : Prop) : bit (P ∧ Q) = bit P * bit Q := by
  by_cases h : P
  · rw [bit_on h,one_mul];simp [h]
  rw [bit_off h,zero_mul];exact bit_off (fun e => h e.1)
lemma bit_neg (P : Prop) : bit (¬ P) = 1-bit P := by
  by_cases h : P <;> simp [bit,h]
lemma bit_mul (P : Prop) [Decidable P] (x : ℝ) : bit P * x = if P then x else 0 := by
  split
  next h => rw [bit_on h,one_mul]
  next h => rw [bit_off h,zero_mul]

def meets (a b : ℕ) (j : ℤ) (n : ℕ) := (a:ℤ) ∣ j+(b:ℤ)*n

lemma residue_exists (ha : 0 < a) (hc : Nat.Coprime a b) (j : ℤ) :
    ∃ t : ℕ, meets a b j t ∧ ∀ n, meets a b j n ↔ n ≡ t [MOD a] := by
  obtain ⟨r,s,he⟩ := hc.isCoprime
  let t := -j*s
  let u := (t%(a:ℤ)).toNat
  have h0 : 0 < (a:ℤ) := by exact_mod_cast ha
  have hu : (u:ℤ) = t % (a:ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ h0.ne')
  have ht : meets a b j u := by
    use j*r-b*(t/a)
    rw [hu,Int.emod_def]
    dsimp [t]
    linear_combination -j*he
  refine ⟨u,ht,fun n => ?_⟩
  rw [Nat.modEq_iff_dvd]
  constructor
  · intro h
    refine hc.isCoprime.dvd_of_dvd_mul_left ?_
    convert dvd_sub ht h using 1
    ring
  intro h
  unfold meets
  convert dvd_sub ht (dvd_mul_of_dvd_right h (b:ℤ)) using 1
  ring

lemma sum_residue_once (ha : 0 < a) (t : ℕ) :
    ∑ i ∈ range a, bit (i ≡ t [MOD a]) = 1 := by
  rw [sum_eq_single_of_mem (t%a) (mem_range.mpr (Nat.mod_lt _ ha))]
  · exact bit_on (Nat.mod_modEq t a)
  intro i hi hne
  exact bit_off fun h => hne ((h.trans (Nat.mod_modEq t a).symm).eq_of_lt_of_lt
    (mem_range.mp hi) (Nat.mod_lt _ ha))

lemma sum_residue (ha : 0 < a) (hd : a ∣ v) (t : ℕ) :
    ∑ i ∈ range v, bit (i ≡ t [MOD a]) = (v:ℝ)/a := by
  obtain ⟨m,rfl⟩ := hd
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ,sum_range_add,ih]
    have g : ∀ n, (a*m+n ≡ t [MOD a]) ↔ n ≡ t [MOD a] := by
      intro n
      have e : a*m+n ≡ n [MOD a] := by simp [Nat.ModEq,Nat.add_mod]
      exact ⟨fun h => e.symm.trans h,fun h => e.trans h⟩
    simp_rw [g]
    rw [sum_residue_once ha]
    push_cast
    field_simp

lemma sum_meets (ha : 0 < a) (hc : Nat.Coprime a b) (hd : a ∣ v) (j : ℤ) :
    ∑ n ∈ range v, bit (meets a b j n) = (v:ℝ)/a := by
  obtain ⟨t,-,ht⟩ := residue_exists ha hc j
  simp_rw [ht]
  exact sum_residue ha hd t

lemma lift_residue (hp : Nat.Coprime a p) (t : ℕ) :
    ∃ u : ℕ, ∀ n, (n ≡ t [MOD a] ∧ p ∣ n) ↔ n ≡ u [MOD a*p] := by
  obtain ⟨u,h1,h2⟩ := Nat.chineseRemainder hp t 0
  refine ⟨u,fun n => ?_⟩
  rw [← Nat.modEq_and_modEq_iff_modEq_mul hp,← Nat.modEq_zero_iff_dvd]
  exact and_congr ⟨fun h => h.trans h1.symm,fun h => h.trans h1⟩
    ⟨fun h => h.trans h2.symm,fun h => h.trans h2⟩

def shun (P : Finset ℕ) (n : ℕ) := ∀ p ∈ P, ¬ p ∣ n
def propn (P : Finset ℕ) := ∏ p ∈ P, (1-1/(p:ℝ))

lemma shun_count {P : Finset ℕ} (hp : Primes P) (hd : ∀ p ∈ P, p ∣ v)
    (ha : 0 < a) (h : a ∣ v) (hc : ∀ p ∈ P, ¬ p ∣ a) (t : ℕ) :
    ∑ n ∈ range v, bit (shun P n) * bit (n ≡ t [MOD a]) = (v:ℝ)/a * propn P := by
  induction P using Finset.induction_on generalizing a t with
  | empty => simpa [shun,bit_on,propn] using sum_residue ha h t
  | @insert p P hn ih =>
    have hp' := hp p (mem_insert_self ..)
    have cp := (hp'.coprime_iff_not_dvd.mpr (hc p (mem_insert_self ..))).symm
    obtain ⟨u,hu⟩ := lift_residue cp t
    have he (n : ℕ) : bit (shun (insert p P) n) * bit (n ≡ t [MOD a]) =
        bit (shun P n) * bit (n ≡ t [MOD a]) -
          bit (shun P n) * bit (n ≡ u [MOD a*p]) := by
      rw [← hu,bit_and]
      have e : shun (insert p P) n ↔ ¬ p ∣ n ∧ shun P n := by simp [shun]
      rw [e,bit_and,bit_neg]
      ring
    have ih' {z : ℕ} := ih (a:=z) (fun q hq => hp q (mem_insert_of_mem hq))
      (fun q hq => hd q (mem_insert_of_mem hq))
    simp_rw [he]
    rw [sum_sub_distrib,ih' ha h (fun q hq => hc q (mem_insert_of_mem hq)) t,
      ih' (mul_pos ha hp'.pos) (cp.mul_dvd_of_dvd_of_dvd h (hd p (mem_insert_self ..))) _ u]
    · unfold propn
      have := hp'.pos
      rw [prod_insert hn]
      push_cast
      field_simp
    intro q hq
    have hq' := hp q (mem_insert_of_mem hq)
    rw [hq'.dvd_mul]
    rintro (d|d)
    · exact hc q (mem_insert_of_mem hq) d
    exact hn ((Nat.prime_dvd_prime_iff_eq hq' hp').mp d ▸ hq)

end Runner
