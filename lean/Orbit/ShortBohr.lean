import Orbit.CyclicPositive

noncomputable section
open Finset
namespace Runner
namespace Graphs
variable {n J i : ℕ} [NeZero n] {B : Finset (ZMod n)}

def digit (J : ℕ) (t : ZMod n) := (4*J*t.val)/n
lemma digit_lt (h : 0 < J) (t : ZMod n) : digit J t < 4*J :=
  (Nat.div_lt_iff_lt_mul (NeZero.pos n)).mpr
    (Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) (by positivity))

lemma digit_bounds (J : ℕ) (t : ZMod n) :
    (digit J t:ℝ)*n ≤ 4*J*t.val ∧ 4*(J:ℝ)*t.val < ((digit J t:ℝ)+1)*n := by
  have h := Nat.lt_mul_div_succ (4*J*t.val) (NeZero.pos n)
  rw [mul_comm n] at h
  exact ⟨by exact_mod_cast Nat.div_mul_le_self (4*J*t.val) n,by exact_mod_cast h⟩

lemma near_digit {x y : ZMod n} (he : digit J x = digit J y) (h : i < J) :
    4*|(((i:ℤ)*(x.val-y.val : ℤ):ℤ):ℝ)| ≤ n := by
  have ha := digit_bounds J x
  rw [he] at ha
  have hb := digit_bounds J y
  have hu : 4*(J:ℝ)*|((x.val:ℝ)-y.val)| ≤ n := by
    rw [← abs_of_nonneg (by positivity : 0 ≤ 4*(J:ℝ)),← abs_mul,abs_le]
    constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2]
  push_cast
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg i),← mul_assoc]
  exact le_trans (by gcongr) hu

lemma bohr (hb : B.Nonempty) (hj : 0 < J) (hk : (4*J)^(large B).card < n) :
    ∃ d : ZMod n, d ≠ 0 ∧ ∀ i < J, (i:ZMod n)*d ∈ four B := by
  let f := fun (x : ZMod n) (r : ↥(large B)) =>
    (⟨digit J ((r.val:ZMod n)*x),digit_lt hj _⟩ : Fin (4*J))
  obtain ⟨x,y,he,hf⟩ := Fintype.exists_ne_map_eq_of_card_lt f
    (by rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,ZMod.card];exact hk)
  refine ⟨x-y,sub_ne_zero.mpr he,fun i hi => in_four hb (fun r hr => ?_)⟩
  have h : digit J ((r:ZMod n)*x) = digit J ((r:ZMod n)*y) :=
    congrArg Fin.val (congrFun hf ⟨r,hr⟩)
  refine phase_near _ _ ?_ (near_digit h hi)
  rw [Int.cast_mul,Int.cast_sub,Int.cast_natCast,Int.cast_natCast,Int.cast_natCast,
    ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
  ring

end Graphs
end Runner
