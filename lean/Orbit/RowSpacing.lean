import Orbit.CrossRows

noncomputable section
open Finset
namespace Runner
namespace Trio
open Slot
variable {r q s : Row} {u : Cell} {K L : ℕ} {a : Slot} {t : ℤ}

lemma cross_cap (hr : length₃ r ≤ L) (hq : length₃ q ≤ K) :
    length₃ (cross r q) ≤ 2*L*K := by
  have h (a b : Slot) :
      (at₃ r a*at₃ q b-at₃ r b*at₃ q a).natAbs ≤ 2*L*K := by
    refine (Int.natAbs_sub_le ..).trans ?_
    rw [Int.natAbs_mul,Int.natAbs_mul,two_mul,add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul ((coord_length r a).trans hr)
      ((coord_length q b).trans hq)) (Nat.mul_le_mul ((coord_length r b).trans hr)
        ((coord_length q a).trans hq))
  apply length_le
  intro i
  cases i
  · exact h y z
  · exact h z x
  exact h x y

lemma annular_cap (hu : Positive u) (hr : length₃ r ≤ L) (hq : length₃ q ≤ K)
    (he : cross r q = mul₃ t (asRow (lowered u))) :
    t.natAbs * span₃ u ≤ 2*L*K := by
  have ht := cross_cap hr hq
  rw [he,mul₃_length,length₃,abs₃_row,← hu.span] at ht
  exact ht

lemma Parallel.pivot (h : Parallel r q) (hp : 0 < length₃ r)
    (ha : (at₃ r a).natAbs = length₃ r) : length₃ q = (at₃ q a).natAbs := by
  refine le_antisymm ?_ (coord_length ..)
  apply length_le
  intro i
  have g := congrArg Int.natAbs (h a i)
  rw [Int.natAbs_mul,Int.natAbs_mul,ha] at g
  exact Nat.le_of_mul_le_mul_left (g.trans_le
    (Nat.mul_le_mul_right _ (coord_length r i))) hp

def slotIndex (K L : ℕ) (w : ℤ) := (w+K).toNat / L

lemma slotIndex_bound (h : t.natAbs ≤ K) :
    slotIndex K L t ∈ range (2*K/L+1) := by
  rw [mem_range,slotIndex,Nat.lt_succ_iff]
  exact Nat.div_le_div_right (by omega)

lemma slotIndex_diff {w : ℤ} (h : t.natAbs ≤ K) (g : w.natAbs ≤ K) (hp : 0 < L)
    (he : slotIndex K L t = slotIndex K L w) : (t-w).natAbs < L := by
  have h1 := Nat.mod_add_div (t+K).toNat L
  have h2 := Nat.mod_add_div (w+K).toNat L
  have h3 := Nat.mod_lt (t+K).toNat hp
  have h4 := Nat.mod_lt (w+K).toNat hp
  unfold slotIndex at he
  rw [he] at h1
  omega

def allOn (u : Cell) (K : ℕ) := allRows K u.1 u.2.1 u.2.2
def listed (u : Cell) (K : ℕ) := rows K u.1 u.2.1 u.2.2

lemma mem_allOn : q ∈ allOn u K ↔ q ≠ 0 ∧ length₃ q ≤ K ∧ dot u q = 0 := by
  rw [allOn,allRows,mem_returns,length_box];rfl
lemma mem_listed : q ∈ listed u K ↔ length₃ q ≤ K ∧ full q ∧ dot u q = 0 := by
  rw [listed,rows_iff,length_box];rfl
lemma listed_sub (u : Cell) (K : ℕ) : listed u K ⊆ allOn u K := filter_subset ..

lemma slot_identifies (hr : r ∈ allOn u K) (hq : q ∈ allOn u K) (hs : s ∈ allOn u K)
    (hm : ∀ q ∈ allOn u K, length₃ r ≤ length₃ q)
    (ha : (at₃ r a).natAbs = length₃ r) (h : cross r q = cross r s)
    (hc : slotIndex K (length₃ r) (at₃ q a) = slotIndex K (length₃ r) (at₃ s a)) :
    q=s := by
  have hp := length_pos (mem_allOn.mp hr).1
  have h1 := (mem_allOn.mp hq).2
  have h2 := (mem_allOn.mp hs).2
  have hg : Parallel r (q-s) := cross_zero.mp (by rw [cross_sub,h,sub_self])
  have hl : length₃ (q-s) < length₃ r := by
    rw [hg.pivot hp ha,at₃_sub]
    exact slotIndex_diff ((coord_length ..).trans h1.1) ((coord_length ..).trans h2.1) hp hc
  by_contra e
  exact hl.not_ge (hm (q-s) (mem_allOn.mpr ⟨sub_ne_zero.mpr e,
    hl.le.trans (mem_allOn.mp hr).2.1,by rw [dot_sub,h1.2,h2.2,sub_zero]⟩))

end Trio
end Runner
