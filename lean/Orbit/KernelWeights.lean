import Orbit.PrimeBudget
import Orbit.Coordinates

noncomputable section
open Finset
namespace Runner

def tariff (thin : Bool) (p : ℕ) := if thin then discount p else 1
def bonus (thin : Bool) (p : ℕ) := if thin then 1 else price p
def face (thin : Bool) (p a b : ℕ) := if a=b then (1:ℝ) else tariff thin p

def hurdle (thin : Bool) (p a b : ℕ) := bonus thin p / damp p ^ vgap a b

def panel (thin : Bool) (D : Finset ℕ) (u v p : ℕ) :=
  if p ∈ D then hurdle thin p (ord p u) (ord p v)
  else face thin p (ord p u) (ord p v)

def pay (thin : Bool) (E : Finset (ℕ × ℕ)) (P D : Finset ℕ) (u v : ℕ) :=
  if (u,v) ∈ E then ∏ p ∈ P, panel thin D u v p else (0:ℝ)

def mask (n : ℕ) := ∏ p ∈ n.primeFactors, discount p

variable {p i j u v : ℕ} {P D : Finset ℕ}

lemma tariff_range (thin : Bool) (p : ℕ) : 0 ≤ tariff thin p ∧ tariff thin p ≤ 1 := by
  cases thin
  · exact ⟨zero_le_one,le_rfl⟩
  exact discount_range _

lemma face_range (thin : Bool) (p i j : ℕ) : 0 ≤ face thin p i j ∧ face thin p i j ≤ 1 := by
  unfold face
  split
  · exact ⟨zero_le_one,le_rfl⟩
  exact tariff_range _ _

lemma bonus_ge (thin : Bool) (p : ℕ) : 1 ≤ bonus thin p := by
  cases thin
  · exact price_ge _
  exact le_rfl

lemma hurdle_nn (thin : Bool) (p a b : ℕ) : 0 ≤ hurdle thin p a b :=
  div_nonneg (zero_le_one.trans (bonus_ge thin p)) (pow_nonneg (damp_nn _) _)

lemma pay_nn (thin : Bool) (E : Finset (ℕ × ℕ)) (P D : Finset ℕ) (u v : ℕ) :
    0 ≤ pay thin E P D u v := by
  unfold pay
  split
  · apply prod_nonneg
    intro p _
    unfold panel
    split
    · exact hurdle_nn _ _ _ _
    exact (face_range ..).1
  exact le_rfl

lemma swap_pay {thin : Bool} (E : Finset (ℕ × ℕ)) (hp : p ∈ P) (hd : p ∉ D)
    (a b : ℕ) (hu : ord p u = a) (hv : ord p v = b) :
    hurdle thin p a b * pay thin E P D u v =
    face thin p a b * pay thin E P (insert p D) u v := by
  subst a b
  unfold pay
  split
  · rw [← mul_prod_erase _ _ hp,← mul_prod_erase P (panel thin (insert p D) u v) hp]
    have e : ∏ q ∈ P.erase p, panel thin D u v q =
        ∏ q ∈ P.erase p, panel thin (insert p D) u v q := by
      apply prod_congr rfl
      exact fun q hq => by simp [panel,(mem_erase.mp hq).1]
    rw [e]
    simp only [panel, if_neg hd, mem_insert_self, if_true]
    ring
  simp

lemma mask_range (n : ℕ) : 0 ≤ mask n ∧ mask n ≤ 1 := by
  exact ⟨prod_nonneg fun _ _ => (discount_range _).1,
    prod_le_one (fun _ _ => (discount_range _).1) fun _ _ => (discount_range _).2⟩

lemma mask_red (hu : 0 < u) (hv : 0 < v) (h : ∀ p, p ∉ P → ord p u = 0) :
    mask (red u v) = ∏ p ∈ P, if ord p v < ord p u then discount p else (1:ℝ) := by
  have e : (red u v).primeFactors = P.filter (fun p => ord p v < ord p u) := by
    ext p
    rw [← ord_prime_mem,ord_red hu hv, mem_filter,tsub_pos_iff_lt]
    exact ⟨fun e => ⟨by by_contra n; rw [h p n] at e; omega, e⟩, fun he => he.2⟩
  rw [mask,e,prod_filter]

lemma initial_entry (thin : Bool) {E : Finset (ℕ × ℕ)} (he : (u,v) ∈ E)
    (hu : 0 < u) (hv : 0 < v) (h : ∀ p, p ∉ P → ord p u = 0)
    (g : ∀ p, p ∉ P → ord p v = 0) :
    pay thin E P ∅ u v = if thin then mask (red u v) * mask (red v u) else 1 := by
  rw [pay,if_pos he]
  cases thin
  · simp [panel, face, tariff]
  simp only [if_true]
  rw [mask_red hu hv h, mask_red hv hu g, ← prod_mul_distrib]
  refine prod_congr rfl fun p _ => ?_
  rcases lt_trichotomy (ord p u) (ord p v) with h'|h'|h'
  · simp [panel,face,tariff,h'.ne,h',not_lt.mpr h'.le]
  · simp [panel,face,h']
  simp [panel,face,tariff,h'.ne',h',not_lt.mpr h'.le]

end Runner
