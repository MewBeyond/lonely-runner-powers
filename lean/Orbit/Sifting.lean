import Orbit.Residues
import Orbit.KernelWeights

noncomputable section
open Finset
namespace Runner

def factorsOn (n : ℕ) := small.filter (fun p => p ∣ n)
def raiseBy (n : ℕ) := ∏ p ∈ factorsOn n, densityCost p
def sieveWt (v n : ℕ) := 4/45 * raiseBy v * bit (shun (factorsOn v) n)

variable {a b p v n : ℕ} {P : Finset ℕ}

lemma density_ge (hp : Nat.Prime p) : 1 ≤ densityCost p := by
  have h : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  rw [densityCost,Nat.cast_sub hp.one_lt.le,Nat.cast_one,le_div_iff₀ (by linarith)]
  linarith

lemma density_part (h : P ⊆ small) :
    (∏ p ∈ P, densityCost p)*propn P = 1 := by
  rw [propn,← prod_mul_distrib]
  refine prod_eq_one fun p hp => ?_
  have hl := (small_mem.mp (h hp)).1.one_lt
  have ha : (1:ℝ) < p := by exact_mod_cast hl
  rw [densityCost,Nat.cast_sub hl.le,Nat.cast_one]
  have h1 : 0 < (p:ℝ)-1 := by linarith
  field_simp

lemma factors_sub (n : ℕ) : factorsOn n ⊆ small := filter_subset ..
lemma factors_mono (h : a ∣ v) : factorsOn a ⊆ factorsOn v := by
  intro p hp
  obtain ⟨hp,hd⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨hp,hd.trans h⟩

lemma raise_range (n : ℕ) : 1 ≤ raiseBy n ∧ raiseBy n ≤ 45/4 := by
  have h : ∀ p ∈ small, 1 ≤ densityCost p := fun _ hp => density_ge (small_mem.mp hp).1
  refine ⟨?_,(prod_mono_set (factors_sub n) h).trans density_total⟩
  simpa only [prod_empty] using prod_mono_set
    (show ∅ ⊆ factorsOn n from empty_subset _) (fun _ hp => h _ (factors_sub n hp))

lemma sieve_range (v n : ℕ) : 0 ≤ sieveWt v n ∧ sieveWt v n ≤ 1 := by
  rcases bit_cases (shun (factorsOn v) n) with h|h
  · simp [sieveWt,h]
  rw [sieveWt,h,mul_one]
  constructor <;> linarith [(raise_range v).1,(raise_range v).2]

lemma sieve_total (v : ℕ) : ∑ n ∈ range v, sieveWt v n = 4/45 * v := by
  have h := shun_count (P:=factorsOn v)
    (fun _ hp => (small_mem.mp (factors_sub _ hp)).1)
    (fun _ hp => (mem_filter.mp hp).2) (a:=1) zero_lt_one (one_dvd v)
    (fun _ hp => (small_mem.mp (factors_sub _ hp)).1.not_dvd_one) 0
  simp only [Nat.modEq_one,bit_on,mul_one,Nat.cast_one,div_one] at h
  unfold sieveWt
  rw [← mul_sum,h]
  have he : raiseBy v*propn (factorsOn v) = 1 := density_part (factors_sub v)
  linear_combination (4/45*v)*he

lemma unit_forced (ha : p ∣ a) (hp : Nat.Prime p) (h : meets a b 1 n) : ¬p ∣ n := by
  intro hn
  have g : (p:ℤ) ∣ 1+(b:ℤ)*n := dvd_trans (by exact_mod_cast ha : (p:ℤ) ∣ (a:ℤ)) h
  have g' := dvd_mul_of_dvd_right (by exact_mod_cast hn : (p:ℤ) ∣ (n:ℤ)) (b:ℤ)
  have f : (p:ℤ) ∣ 1 := (dvd_add_left g').mp g
  exact hp.not_dvd_one (by exact_mod_cast f)

lemma sieve_meets (ha : 0 < a) (hd : a ∣ v) (hc : Nat.Coprime a b) :
    ∑ n ∈ range v, sieveWt v n * bit (meets a b 1 n) =
      4/45 * (v:ℝ)/a * raiseBy a := by
  let P := factorsOn v \ factorsOn a
  obtain ⟨t,-,ht⟩ := residue_exists ha hc 1
  have hP : P ⊆ small := sdiff_subset.trans (factors_sub v)
  have hm : ∀ n, bit (shun (factorsOn v) n) * bit (meets a b 1 n) =
      bit (shun P n)*bit (n ≡ t [MOD a]) := by
    intro n
    rw [← ht n]
    by_cases h : meets a b 1 n
    · have h' : shun (factorsOn v) n ↔ shun P n := by
        refine ⟨fun u p hp => u p (mem_sdiff.mp hp).1,fun u p hp => ?_⟩
        by_cases g : p ∈ factorsOn a
        · exact unit_forced (mem_filter.mp g).2 (small_mem.mp (factors_sub a g)).1 h
        exact u p (mem_sdiff.mpr ⟨hp,g⟩)
      rw [h']
    rw [bit_off h,mul_zero,mul_zero]
  have h := shun_count (P:=P) (fun _ hp => (small_mem.mp (hP hp)).1)
    (fun _ hp => (mem_filter.mp (mem_sdiff.mp hp).1).2) ha hd
    (fun _ hp h => (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨hP hp,h⟩)) t
  have hev : raiseBy v * propn P = raiseBy a := by
    unfold raiseBy
    rw [← prod_sdiff (factors_mono hd),mul_right_comm, density_part hP,one_mul]
  simp_rw [sieveWt,mul_assoc (4/45*raiseBy v),hm]
  rw [← mul_sum,h,← hev]
  ring

lemma mask_product (ha : 0 < a) :
    mask a = ∏ p ∈ factorsOn a, discount p := by
  have h : factorsOn a ⊆ a.primeFactors := fun p hp => Nat.mem_primeFactors.mpr
    ⟨(small_mem.mp (factors_sub _ hp)).1,(mem_filter.mp hp).2,ha.ne'⟩
  refine (prod_subset h ?_).symm
  intro p hp hn
  exact if_neg fun e => hn (mem_filter.mpr ⟨e,(Nat.mem_primeFactors.mp hp).2.1⟩)

lemma local_pay (hp : p ∈ small) : 1-discount p ≤ 16*(densityCost p-1) := by
  have h := (small_mem.mp hp).1.one_lt
  have g : (1:ℝ) < p := by exact_mod_cast h
  rw [discount,if_pos hp,basic,densityCost,Nat.cast_sub h.le,Nat.cast_one]
  have g' : (p:ℝ) ≤ ((p-17:ℕ):ℝ)+17 := by exact_mod_cast (show p ≤ p-17+17 by omega)
  have : 0 < (p:ℝ)-1 := by linarith
  field_simp
  linarith

lemma raise_gain (ha : 0 < a) : 1+(1-mask a)/16 ≤ raiseBy a := by
  rw [mask_product ha,raiseBy]
  suffices ∀ P ⊆ small, 1+(1-∏ p ∈ P, discount p)/16 ≤ ∏ p ∈ P, densityCost p from
    this _ (factors_sub a)
  intro P
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P hp ih =>
    intro h
    have hm := h (mem_insert_self ..)
    have h1 := density_ge (small_mem.mp hm).1
    have h2 := local_pay hm
    have h3 : (∏ p ∈ P, discount p) ≤ 1 :=
      prod_le_one (fun _ _ => (discount_range _).1) fun _ _ => (discount_range _).2
    have h4 := ih (subset_trans (subset_insert p P) h)
    rw [prod_insert hp,prod_insert hp]
    nlinarith [(discount_range p).2]
end Runner
