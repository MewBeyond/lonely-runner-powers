import Orbit.ThreeSlots

noncomputable section
open Finset
namespace Runner
namespace Trio
open Slot
variable {q r : Row} {d : ℕ} {u : Cell}

lemma gcd₃_dvd (u : Cell) (i : Slot) : gcd₃ u ∣ at₃ u i := by
  cases i
  · exact Nat.gcd_dvd_left ..
  · exact (Nat.gcd_dvd_right ..).trans (Nat.gcd_dvd_left ..)
  exact (Nat.gcd_dvd_right ..).trans (Nat.gcd_dvd_right ..)

lemma dvd_gcd₃ (h : ∀ i, d ∣ at₃ u i) : d ∣ gcd₃ u :=
  Nat.dvd_gcd (h x) (Nat.dvd_gcd (h y) (h z))
lemma gcd₃_scale (d : ℕ) (u : Cell) : gcd₃ (scale₃ d u) = d*gcd₃ u := by
  simp only [gcd₃,scale₃,Nat.gcd_mul_left]

lemma top₃_scale (d : ℕ) (u : Cell) : top₃ (scale₃ d u) = d*top₃ u := by
  obtain ⟨a,h⟩ := top_attained u
  apply le_antisymm
  · exact top_le fun i => (at_scale ..).trans_le (Nat.mul_le_mul_left _ (coord_top ..))
  rw [← h,← at_scale]
  exact coord_top ..

lemma abs₃_mul (n : ℤ) (r : Row) : abs₃ (mul₃ n r) = scale₃ n.natAbs (abs₃ r) := by
  simp only [mul₃,abs₃,scale₃,Int.natAbs_mul]

lemma abs₃_row (u : Cell) : abs₃ (asRow u) = u := by simp [asRow,abs₃]

lemma mul₃_content (n : ℤ) (r : Row) : content (mul₃ n r) = n.natAbs * content r := by
  rw [content,abs₃_mul,gcd₃_scale];rfl
lemma mul₃_length (n : ℤ) (r : Row) : length₃ (mul₃ n r) = n.natAbs * length₃ r := by
  rw [length₃,abs₃_mul,top₃_scale];rfl

lemma content_pos (hq : q ≠ 0) : 0 < content q := by
  by_contra! h
  apply hq
  refine at₃_ext fun a => ?_
  have g := gcd₃_dvd (abs₃ q) a
  rw [at_abs,show gcd₃ (abs₃ q)=0 from Nat.eq_zero_of_le_zero h,zero_dvd_iff] at g
  rw [at₃_zero];omega

lemma length_pos (hq : q ≠ 0) : 0 < length₃ q := by
  by_contra! h
  apply hq
  refine at₃_ext fun a => ?_
  have := coord_length q a
  rw [at₃_zero];omega

lemma content_dvd (r : Row) (a : Slot) : (content r:ℤ) ∣ at₃ r a := by
  rw [← Int.dvd_natAbs,Int.natCast_dvd_natCast,← at_abs];exact gcd₃_dvd ..

lemma reduce_row (hq : q ≠ 0) :
    ∃ r, content r = 1 ∧ q = mul₃ (content q) r := by
  let f := fun a => at₃ q a / (content q:ℤ)
  let r : Row := (f x,f y,f z)
  have he : q = mul₃ (content q) r := by
    refine at₃_ext fun a => ?_
    rw [at_mul,show at₃ r a = f a by cases a <;> rfl]
    exact (Int.mul_ediv_cancel' (content_dvd q a)).symm
  refine ⟨r,?_,he⟩
  have h := congrArg content he
  rw [mul₃_content,Int.natAbs_natCast] at h
  exact Nat.eq_of_mul_eq_mul_left (content_pos hq) (h.symm.trans (mul_one _).symm)

def lowered (u : Cell) : Cell := (u.1/gcd₃ u,u.2.1/gcd₃ u,u.2.2/gcd₃ u)

lemma at_lowered (u : Cell) (a : Slot) : at₃ (lowered u) a = at₃ u a/gcd₃ u := by cases a <;> rfl
lemma scale_lowered (u : Cell) : scale₃ (gcd₃ u) (lowered u) = u := by
  refine at₃_ext fun a => ?_
  rw [at_scale,at_lowered,Nat.mul_div_cancel' (gcd₃_dvd ..)]

lemma Positive.gcd (hu : Positive u) : 0 < gcd₃ u := Nat.gcd_pos_of_pos_left _ (hu x)

lemma Positive.lower (hu : Positive u) : Positive (lowered u) := by
  intro a
  have h := hu a
  rw [← scale_lowered u,at_scale] at h
  exact Nat.pos_of_mul_pos_left h

lemma Positive.reduce (hu : Positive u) : gcd₃ (lowered u) = 1 := by
  have h := gcd₃_scale (gcd₃ u) (lowered u)
  rw [scale_lowered] at h
  exact Nat.eq_of_mul_eq_mul_left hu.gcd (h.symm.trans (mul_one _).symm)

lemma Positive.span (hu : Positive u) : span₃ u = top₃ (lowered u) := by
  have h := top₃_scale (gcd₃ u) (lowered u)
  rw [scale_lowered] at h
  rw [span₃,h,Nat.mul_div_cancel_left _ hu.gcd]

end Trio
end Runner
