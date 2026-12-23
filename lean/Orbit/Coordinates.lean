import Orbit.Base

noncomputable section
open Finset
namespace Runner

/-- The first coordinate of a primitive ratio. -/
def red (u v : ℕ) := u / u.gcd v

def high (u v : ℕ) := max (red u v) (red v u)

def ord (p u : ℕ) := u.factorization p

def pack (P : Finset ℕ) (e : ℕ → ℕ) := ∏ p ∈ P, p ^ e p

def Covers (P S : Finset ℕ) := ∀ i ∈ S, ∀ p, p ∉ P → ord p i = 0
def Primes (P : Finset ℕ) := ∀ p ∈ P, Nat.Prime p
def PosSet (S : Finset ℕ) := ∀ i ∈ S, 0 < i

variable {i j p n f u v : ℕ} {P S T : Finset ℕ}

lemma red_pos (hi : 0 < i) (j : ℕ) : 0 < red i j := Nat.div_gcd_pos_of_pos_left j hi
lemma red_dvd (i j : ℕ) : red i j ∣ i := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left i j)
lemma red_mul (i j : ℕ) : red i j * i.gcd j = i := Nat.div_mul_cancel (Nat.gcd_dvd_left ..)
lemma red_mul' (i j : ℕ) : red j i * i.gcd j = j := by rw [Nat.gcd_comm,red_mul]
lemma red_cross (i j : ℕ) : red i j * j = red j i * i := by
  calc
    _ = red i j * (red j i * i.gcd j) := by rw [red_mul']
    _ = red j i * (red i j * i.gcd j) := by ring
    _ = _ := by rw [red_mul]
lemma red_cop (hi : 0 < i) (j : ℕ) : Nat.Coprime (red i j) (red j i) := by
  unfold red
  rw [Nat.gcd_comm j]
  exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ hi)
lemma red_inj (hf : 0 < f) (ha : red i f = red j f) (hb : red f i = red f j) :
    i = j := by
  have e := red_cross i f
  rw [ha,hb,red_cross] at e
  exact (Nat.eq_of_mul_eq_mul_left (red_pos hf _) e).symm

lemma ord_red (hi : 0 < i) (hj : 0 < j) (p : ℕ) :
    ord p (red i j) = ord p i - ord p j := by
  unfold ord red
  rw [Nat.factorization_div (Nat.gcd_dvd_left ..), Nat.factorization_gcd hi.ne' hj.ne']
  simp only [Finsupp.tsub_apply,Finsupp.inf_apply]
  omega

lemma ord_mul (hi : 0 < i) (hj : 0 < j) (p : ℕ) :
    ord p (i*j) = ord p i + ord p j := by
  unfold ord
  rw [Nat.factorization_mul hi.ne' hj.ne']
  rfl

lemma ord_prime_mem : 0 < ord p i ↔ p ∈ i.primeFactors := by
  rw [Nat.pos_iff_ne_zero,ord,ne_eq,Nat.factorization_eq_zero_iff,Nat.mem_primeFactors]
  tauto

lemma ord_of_not_mem (h : p ∉ i.primeFactors) : ord p i = 0 :=
  Nat.eq_zero_of_not_pos fun he => h (ord_prime_mem.mp he)

lemma pack_pos (hP : Primes P) (e : ℕ → ℕ) : 0 < pack P e :=
  prod_pos fun p hp => pow_pos (hP p hp).pos _

lemma ord_pack (hP : Primes P) (e : ℕ → ℕ) (p : ℕ) :
    ord p (pack P e) = if p ∈ P then e p else 0 := by
  unfold ord pack
  rw [Nat.factorization_prod_apply (fun q hq => (pow_pos (hP q hq).pos (e q)).ne')]
  have he : ∀ q ∈ P, (q ^ e q).factorization p = if p=q then e p else 0 := by
    intro q hq
    rw [Nat.factorization_pow,(hP q hq).factorization]
    by_cases t : p=q
    · simp [t]
    simp [t]
  rw [sum_congr rfl he]
  simp

lemma cover_exists (S T : Finset ℕ) :
    ∃ P, Primes P ∧ Covers P S ∧ Covers P T := by
  let P := (S ∪ T).biUnion Nat.primeFactors
  have h : Covers P (S ∪ T) := by
    intro i hi p hp
    exact ord_of_not_mem fun hh => hp (mem_biUnion.mpr ⟨i,hi,hh⟩)
  refine ⟨P, ?_,fun i hi => h i (mem_union_left _ hi),fun i hi => h i (mem_union_right _ hi)⟩
  intro p hp
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hp
  exact (Nat.mem_primeFactors.mp hi).1

lemma Covers.sub (hs : Covers P S) (ht : T ⊆ S) : Covers P T :=
  fun i hi => hs i (ht hi)
lemma PosSet.sub (hs : PosSet S) (ht : T ⊆ S) : PosSet T :=
  fun i hi => hs i (ht hi)
lemma Primes.sub (hs : Primes S) (ht : T ⊆ S) : Primes T :=
  fun i hi => hs i (ht hi)

end Runner
