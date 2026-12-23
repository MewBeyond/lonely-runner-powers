import Orbit.Gaps

noncomputable section
open Finset
namespace Runner

def ranksAt (S : Finset ℕ) (p : ℕ) := S.image (ord p)
def index (S : Finset ℕ) (p v : ℕ) :=
  ((ranksAt S p).filter (· < ord p v)).card
def code (S : Finset ℕ) (v : ℕ) := pack v.primeFactors (fun p => index S p v)

variable {h p v w a b : ℕ} {S : Finset ℕ}

lemma level_mem (p : ℕ) (hv : v ∈ S) : ord p v ∈ ranksAt S p := mem_image_of_mem _ hv

lemma ValGap.level (H : ValGap h S) (ha : a ∈ ranksAt S p) (hb : b ∈ ranksAt S p)
    (hlt : a < b) : a+h ≤ b := by
  obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hb
  exact H.sep hu hv _ hlt

lemma ValGap.count_ranksAt (H : ValGap h S) (a : ℕ) (hb : b ∈ ranksAt S p) :
    ((ranksAt S p).filter fun e => a ≤ e ∧ e < b).card*h ≤ b-a := by
  let I := (ranksAt S p).filter fun e => a ≤ e ∧ e < b
  let f := fun z : ℕ × ℕ => z.1+z.2
  have hr : (I ×ˢ range h).image f ⊆ Ico a b := by
    intro x hx
    obtain ⟨⟨i,j⟩,g,rfl⟩ := mem_image.mp hx
    obtain ⟨hi,hj⟩ := mem_product.mp g
    obtain ⟨he,hu,hl⟩ := mem_filter.mp hi
    exact mem_Ico.mpr ⟨hu.trans (Nat.le_add_right ..),
      (Nat.add_lt_add_left (mem_range.mp hj) i).trans_le (H.level he hb hl)⟩
  have hin : Set.InjOn f ↑(I ×ˢ range h) := by
    rintro ⟨i,j⟩ g ⟨u,v⟩ e h0
    obtain ⟨hi,hj⟩ := mem_product.mp g
    obtain ⟨hu,hv⟩ := mem_product.mp e
    have h1 := (mem_filter.mp hi).1
    have h2 := (mem_filter.mp hu).1
    change i+j=u+v at h0
    have h3 : j<h := mem_range.mp hj
    have h4 : v<h := mem_range.mp hv
    rcases lt_trichotomy i u with q|q|q
    · have := H.level h1 h2 q
      omega
    · exact Prod.ext q (show j=v by omega)
    have := H.level h2 h1 q
    omega
  have hh := card_le_card hr
  rw [card_image_of_injOn hin,card_product,card_range,Nat.card_Ico] at hh
  exact hh

lemma index_eq (S : Finset ℕ) (p v w : ℕ) :
    index S p v - index S p w =
      ((ranksAt S p).filter fun e => ord p w ≤ e ∧ e < ord p v).card := by
  let A := (ranksAt S p).filter (· < ord p v)
  let B := (ranksAt S p).filter (· < ord p w)
  have e : ((ranksAt S p).filter fun e => ord p w ≤ e ∧ e < ord p v) = A \ B := by
    ext i
    simp only [A,B,mem_filter,mem_sdiff]
    grind
  rw [e]
  rcases le_total (ord p w) (ord p v) with h|h
  · exact (card_sdiff_of_subset (show B ⊆ A from fun _ g =>
      mem_filter.mpr ⟨(mem_filter.mp g).1,lt_of_lt_of_le (mem_filter.mp g).2 h⟩)).symm
  have h1 : A ⊆ B := fun _ g => mem_filter.mpr ⟨(mem_filter.mp g).1,lt_of_lt_of_le (mem_filter.mp g).2 h⟩
  rw [sdiff_eq_empty_iff_subset.mpr h1,card_empty]
  exact Nat.sub_eq_zero_of_le (card_le_card h1)

lemma code_pos (S : Finset ℕ) (v : ℕ) : 0 < code S v :=
  pack_pos (fun _ g => Nat.prime_of_mem_primeFactors g) _

lemma code_ord (S : Finset ℕ) (v p : ℕ) : ord p (code S v) = index S p v := by
  rw [code,ord_pack (fun _ g => Nat.prime_of_mem_primeFactors g)]
  split
  · rfl
  next h => simp [index,ord_of_not_mem h]

lemma index_inc (hv : v ∈ S) (h : ord p v < ord p w) : index S p v < index S p w := by
  have h1 : 0 < index S p w - index S p v := by
    rw [index_eq,card_pos]
    exact ⟨ord p v,mem_filter.mpr ⟨level_mem p hv,le_rfl,h⟩⟩
  omega

lemma code_inj (hs : PosSet S) : Set.InjOn (code S) ↑S := by
  intro i hi j hj e
  apply Nat.factorization_inj (show i ≠ 0 from (hs _ hi).ne') (show j ≠ 0 from (hs _ hj).ne')
  ext p
  have h := congrArg (ord p) e
  rw [code_ord,code_ord] at h
  change ord p i = ord p j
  exact le_antisymm (le_of_not_gt fun h' => (index_inc hj h').ne h.symm)
    (le_of_not_gt fun h' => (index_inc hi h').ne h)

lemma ValGap.diff (H : ValGap h S) (hv : v ∈ S) (w p : ℕ) :
    h*(ord p (code S v)-ord p (code S w)) ≤ ord p v - ord p w := by
  rw [code_ord,code_ord,index_eq,mul_comm]
  exact H.count_ranksAt _ (level_mem _ hv)

lemma ValGap.red_code (H : ValGap h S) (hs : PosSet S) (hv : v ∈ S) (hw : w ∈ S) :
    red (code S v) (code S w) ^ h ∣ red v w := by
  apply (Nat.factorization_le_iff_dvd (pow_pos (red_pos (code_pos ..) _) _).ne'
    (red_pos (hs _ hv) w).ne').mp
  intro p
  change ord p (_ ^ _) ≤ ord p _
  rw [ord_pow,ord_red (code_pos ..) (code_pos ..),ord_red (hs _ hv) (hs _ hw)]
  exact H.diff hv _ _

def rankHeight (S : Finset ℕ) (v w : ℕ) := high (code S v) (code S w)
lemma rankHeight_pos (S : Finset ℕ) (v w : ℕ) : 0 < rankHeight S v w :=
  (red_pos (code_pos ..) _).trans_le (le_max_left ..)

lemma ValGap.high_code (H : ValGap h S) (hs : PosSet S) (hv : v ∈ S) (hw : w ∈ S) :
    rankHeight S v w ^ h ≤ high v w := by
  unfold rankHeight high
  have h1 := Nat.le_of_dvd (red_pos (hs _ hv) w) (H.red_code hs hv hw)
  have h2 := Nat.le_of_dvd (red_pos (hs _ hw) v) (H.red_code hs hw hv)
  cases max_choice (red (code S v) (code S w)) (red (code S w) (code S v)) with
  | inl g => rw [g]; exact h1.trans (le_max_left ..)
  | inr g => rw [g]; exact h2.trans (le_max_right ..)

end Runner
