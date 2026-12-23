import Orbit.RootSum

noncomputable section
open Finset
namespace Runner
/-- Unnormalized positive prefix. Omitting index zero matters. -/
def waves (d k Z : ℕ) : ℂ := ∑ z ∈ Icc 1 Z, rootC d ↑(k*z)
variable {N d m n k i j q D : ℕ}

lemma waves_range (d k Z : ℕ) :
    waves d k Z = ∑ z ∈ range Z, rootC d ↑(k*(1+z)) := by
  rw [waves,← Ico_succ_right_eq_Icc,sum_Ico_eq_sum_range,show Order.succ Z - 1 = Z from Nat.succ_sub_one _]

lemma waves_congr (hd : 0 < d) (h : i ≡ j [MOD d]) (Z : ℕ) :
    waves d i Z = waves d j Z := by
  unfold waves
  exact sum_congr rfl fun z _ => by simpa only [Nat.cast_mul] using rootC_mod hd h z

lemma waves_reduce (hN : 0 < N) (n r Z : ℕ) :
    waves N (r*n) Z = waves (red N n) (r*red n N) Z := by
  refine sum_congr rfl fun z _ => ?_
  rw [mul_right_comm r, show r*z*n = n*(r*z) by ring,mul_right_comm r,
    show r*z*red n N = red n N*(r*z) by ring,Nat.cast_mul,Nat.cast_mul (red n N)]
  exact rootC_primitive hN n _

lemma waves_whole (hd : 0 < d) (h : ¬ d ∣ k) :
    waves d k d = 0 := by
  rw [waves_range]
  let f := fun z : ℕ => rootC d ((z:ℤ)*k)
  have he : ∀ i j, i ≡ j [MOD d] → f i = f j := fun _ _ e => rootC_mod hd e _
  have hw := sum_shift_index f d he 1
  have h' : ¬(d:ℤ) ∣ k := by exact_mod_cast h
  have ht : ∑ i ∈ range d, f i = 0 := by
    unfold f;rw [rootC_total hd,if_neg h']
  rw [← ht,← hw]
  refine sum_congr rfl fun i _ => ?_
  unfold f
  rw [mul_comm k,Nat.cast_mul]

lemma waves_cancel (hd : 0 < d) (h : ¬ d ∣ k) (Z : ℕ) :
    waves d k Z = waves d k (Z%d) := by
  induction Z using Nat.strong_induction_on with
  | h Z ih =>
    rcases lt_or_ge Z d with e|e
    · rw [Nat.mod_eq_of_lt e]
    have hw := ih (Z-d) (by omega)
    rw [← Nat.mod_eq_sub_mod e] at hw
    rw [← hw]
    conv_lhs => arg 3; rw [← Nat.add_sub_of_le e]
    rw [waves_range,sum_range_add,← waves_range,waves_whole hd h,zero_add,waves_range]
    refine sum_congr rfl fun i _ => ?_
    have hx : 1+(d+i) ≡ 1+i [MOD d] := Nat.ModEq.add_left 1 (by simp [Nat.ModEq])
    exact rootC_congr hd (hx.mul_left k).dvd

lemma multiple_prefix (hD : 0 < D) (hq : 0 < q) (Z : ℕ) :
    ∑ z ∈ Icc 1 Z, bit (q ∣ D*z) ≤ D*(Z:ℝ)/q := by
  rw [sum_bit]
  have hs : ((Icc 1 Z).filter (fun z => q ∣ D*z)).card ≤ (Icc 1 (D*Z/q)).card := by
    refine card_le_card_of_injOn (fun z => D*z/q) ?_ ?_
    · intro z h
      obtain ⟨hz,h1⟩ := mem_filter.mp h
      obtain ⟨e,g⟩ := mem_Icc.mp hz
      exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (mul_pos hD e) h1) hq,
        Nat.div_le_div_right (Nat.mul_le_mul_left D g)⟩
    intro z h w g he
    apply Nat.eq_of_mul_eq_mul_left hD
    have eq := congrArg (fun i => q*i) he
    dsimp only at eq
    rwa [Nat.mul_div_cancel' (mem_filter.mp h).2,Nat.mul_div_cancel' (mem_filter.mp g).2] at eq
  rw [Nat.card_Icc,Nat.add_sub_cancel] at hs
  rw [le_div_iff₀ (by positivity)]
  exact_mod_cast (Nat.mul_le_of_le_div _ _ _ hs)
end Runner
