import Orbit.RowContent

noncomputable section
open Finset
namespace Runner
namespace Trio
open Slot

def dot (u : Cell) (q : Row) := dir u.1 u.2.1 u.2.2 q

def cross (r q : Row) : Row :=
  (r.2.1*q.2.2-r.2.2*q.2.1,r.2.2*q.1-r.1*q.2.2,r.1*q.2.1-r.2.1*q.1)

def Parallel (r q : Row) := ∀ i j, at₃ r i * at₃ q j = at₃ r j * at₃ q i

variable {r q s : Row} {u : Cell}

lemma cross_zero : cross r q = 0 ↔ Parallel r q := by
  simp only [cross,Prod.mk_eq_zero,sub_eq_zero]
  constructor
  · rintro ⟨h,g,e⟩ i j
    cases i <;> cases j <;> simp only [at₃] <;> first | rfl | assumption | symm;assumption
  exact fun h => ⟨h y z,h z x,h x y⟩

lemma cross_sub (r q s : Row) : cross r (q-s) = cross r q-cross r s := by
  refine at₃_ext fun a => ?_
  cases a <;> simp [at₃,cross] <;> ring

lemma dot_mul (u : Cell) (a : ℤ) (q : Row) : dot u (mul₃ a q) = a * dot u q := by
  unfold dot dir mul₃;dsimp;ring
lemma dot_sub (u : Cell) (r s : Row) : dot u (r-s) = dot u r-dot u s := by
  simp [dot,dir];ring

lemma cross_dir (hr : dot u r = 0) (hq : dot u q = 0) :
    Parallel (asRow u) (cross r q) := by
  unfold dot dir at hr hq
  apply cross_zero.mp
  refine at₃_ext fun i => ?_
  rw [at₃_zero]
  cases i <;> simp only [at₃,cross,asRow]
  · linear_combination r.1 * hq - q.1 * hr
  · linear_combination r.2.1 * hq - q.2.1 * hr
  linear_combination r.2.2 * hq - q.2.2 * hr

lemma Parallel.swap (h : Parallel r q) : Parallel q r := by
  intro i j
  rw [mul_comm,h j i,mul_comm]

lemma Parallel.scale (h : Parallel r q) (a : Slot) :
    mul₃ (at₃ r a) q = mul₃ (at₃ q a) r := by
  apply at₃_ext
  intro i
  rw [at_mul,at_mul,h,mul_comm]

lemma Parallel.divisible (h : Parallel r q) (hr : content r = 1) (a : Slot) :
    at₃ r a ∣ at₃ q a := by
  have g := congrArg content (h.scale a)
  rw [mul₃_content,mul₃_content,hr,mul_one] at g
  exact Int.natAbs_dvd_natAbs.mp ⟨_,g.symm⟩

lemma Parallel.multiple (h : Parallel r q) (hr : content r = 1) :
    ∃ t, q = mul₃ t r := by
  have he : ∃ a, at₃ r a ≠ 0 := by
    by_contra! hh
    have : r = 0 := at₃_ext fun i => (hh i).trans (at₃_zero _).symm
    rw [this] at hr
    norm_num [content,abs₃,gcd₃] at hr
  obtain ⟨a,ha⟩ := he
  obtain ⟨t,ht⟩ := h.divisible hr a
  refine ⟨t,at₃_ext fun i => mul_left_cancel₀ ha ?_⟩
  rw [at_mul,h a i,ht]
  ring

lemma cross_multiple (hu : Positive u) (hr : dot u r = 0) (hq : dot u q = 0) :
    ∃ t, cross r q = mul₃ t (asRow (lowered u)) := by
  have he : Parallel (asRow (lowered u)) (cross r q) := by
    intro i j
    have g := cross_dir hr hq i j
    rw [at_row,at_row] at g
    have h (a : Slot) : at₃ u a = gcd₃ u * at₃ (lowered u) a := by
      rw [← at_scale,scale_lowered]
    rw [h i,h j,Int.natCast_mul,Int.natCast_mul,mul_assoc,mul_assoc] at g
    rw [at_row,at_row]
    exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr hu.gcd.ne') g
  exact he.multiple (by rw [content,abs₃_row,hu.reduce])

end Trio
end Runner
