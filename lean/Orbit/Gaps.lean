import Orbit.Sparse

/-! Compress exponents after division by the common step of a progression.
The gap makes this map injective even when some speeds are nonsquares. -/

noncomputable section
open Finset
namespace Runner

/-- Directed form of the valuation gap. Reversing the entries covers the other sign. -/
def ValGap (h : ℕ) (S : Finset ℕ) :=
  ∀ i ∈ S, ∀ j ∈ S, ∀ p : ℕ, p.Prime → ord p i < ord p j → ord p i+h ≤ ord p j

def Powers (h : ℕ) (S : Finset ℕ) := ∀ v ∈ S, ∃ n : ℕ, v=n^h

variable {h l d i j n p : ℕ} {S U : Finset ℕ}

lemma ValGap.sub (H : ValGap h S) (hu : U ⊆ S) : ValGap h U :=
  fun _ a _ b => H _ (hu a) _ (hu b)

lemma ValGap.weaken (H : ValGap h S) (hl : l ≤ h) : ValGap l S := by
  intro i hi j hj p hp hu
  exact le_trans (Nat.add_le_add_left hl _) (H i hi j hj p hp hu)

lemma ord_pow (p n h : ℕ) : ord p (n^h) = h*ord p n := by
  rw [ord,ord,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]

lemma Powers.gap (H : Powers h S) : ValGap h S := by
  intro i hi j hj p _ hg
  obtain ⟨m,rfl⟩ := H i hi
  obtain ⟨n,rfl⟩ := H j hj
  rw [ord_pow,ord_pow] at hg ⊢
  have he : ord p m + 1 ≤ ord p n := Nat.lt_of_mul_lt_mul_left hg
  simpa only [mul_add,mul_one] using Nat.mul_le_mul_left h he

lemma ValGap.sep (H : ValGap h S) (hi : i ∈ S) (hj : j ∈ S)
    (p : ℕ) (hg : ord p i < ord p j) : ord p i+h ≤ ord p j :=
  H i hi j hj p (Nat.prime_of_mem_primeFactors (ord_prime_mem.mp (Nat.zero_lt_of_lt hg))) hg

def halfIndex (n : ℕ) := pack n.primeFactors (fun p => ord p n / 2)

lemma halfIndex_pos (n : ℕ) : 0 < halfIndex n :=
  pack_pos (fun _ g => Nat.prime_of_mem_primeFactors g) _

lemma halfIndex_ord (n p : ℕ) : ord p (halfIndex n) = ord p n / 2 := by
  rw [halfIndex,ord_pack (fun _ g => Nat.prime_of_mem_primeFactors g)]
  split
  · rfl
  next h => rw [ord_of_not_mem h]

lemma halfIndex_sq (hn : 0 < n) : halfIndex n ^ 2 ≤ n := by
  refine Nat.le_of_dvd hn ((Nat.factorization_le_iff_dvd
    (pow_pos (halfIndex_pos n) 2).ne' hn.ne').mp ?_)
  intro p
  change ord p (halfIndex n ^ 2) ≤ ord p n
  rw [ord_pow,halfIndex_ord]
  omega

lemma ord_quotient (hd : 0 < d) (hi : d ∣ i) (hn : 0 < i/d) (p : ℕ) :
    ord p i = ord p d + ord p (i/d) := by
  exact (congrArg (ord p) (Nat.mul_div_cancel' hi)).symm.trans (ord_mul hd hn _)

lemma ValGap.compress (H : ValGap 2 S) (hs : PosSet S) (hd : 0 < d) (U : ℝ) :
    Set.InjOn (fun i => halfIndex (i/d)) ↑(progression S d U) := by
  intro i hi j hj he
  obtain ⟨hi,ei,ui,-⟩ := mem_progression.mp hi
  obtain ⟨hj,ej,uj,-⟩ := mem_progression.mp hj
  apply Nat.factorization_inj (show i ≠ 0 from (hs _ hi).ne') (show j ≠ 0 from (hs _ hj).ne')
  ext p
  change ord p i = ord p j
  have e : ord p (i/d)/2 = ord p (j/d)/2 :=
    (halfIndex_ord _ _).symm.trans ((congrArg (ord p) he).trans (halfIndex_ord _ _))
  have h1 := ord_quotient hd ei ui p
  have h2 := ord_quotient hd ej uj p
  rcases lt_trichotomy (ord p i) (ord p j) with g|g|g
  · have := H.sep hi hj p g
    omega
  · exact g
  have := H.sep hj hi p g
  omega

lemma ValGap.bound (H : ValGap 2 S) (hs : PosSet S)
    {U B : ℝ} (hb : 0 ≤ B) (hu : U ≤ B^2) (hd : 0 < d) :
    ((progression S d U).card:ℝ) ≤ B := by
  have h : (progression S d U).image (fun i => halfIndex (i/d)) ⊆ Icc 1 ⌊B⌋₊ := by
    intro n hn
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
    refine mem_Icc.mpr ⟨halfIndex_pos _,Nat.le_floor ?_⟩
    obtain ⟨-,-,hp,hq⟩ := mem_progression.mp hi
    have hu' : (halfIndex (i/d):ℝ)^2 ≤ B^2 :=
      le_trans (by exact_mod_cast halfIndex_sq hp : (halfIndex (i/d):ℝ)^2 ≤ (i/d:ℕ)) (hq.trans hu)
    exact le_of_sq_le_sq hu' hb
  have hw := card_le_card h
  rw [card_image_of_injOn (H.compress hs hd U),Nat.card_Icc] at hw
  exact le_trans (Nat.cast_le.mpr (show (progression S d U).card ≤ ⌊B⌋₊ by omega))
    (Nat.floor_le hb)

lemma ValGap.few (H : ValGap 2 S) (hs : PosSet S) {k C ε : ℝ}
    (hk : 0 ≤ k) (he : 0 < ε) (hu : C/ε^2 ≤ k) :
    FewMultiples k C ε S := by
  have h : C ≤ k*ε^2 := (div_le_iff₀ (by positivity)).mp hu
  intro d hd
  exact H.bound hs (mul_nonneg he.le hk) (by linarith [mul_le_mul_of_nonneg_right h hk]) hd

end Runner
