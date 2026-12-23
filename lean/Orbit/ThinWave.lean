import Orbit.CompleteCycles

noncomputable section
open Finset
namespace Runner

def constrained (d D q j z n : ℕ) :=
  if q ∣ rotor D n then rootC d ↑(rotor D n*j*z) else 0

variable {d D q j z n : ℕ}

lemma rotor_size (hq : 0 < q) (hd : q ∣ d) (D : ℕ) :
    ∑ n ∈ range d, bit (q ∣ rotor D n) ≤ (d:ℝ)/q := by
  by_cases hc : q.Coprime D
  · have e (n : ℕ) : q ∣ rotor D n ↔ meets q D 1 n := by
      unfold rotor meets;norm_cast
    simp_rw [e]
    exact (sum_meets hq hc hd 1).le
  have e (n : ℕ) : ¬ q ∣ rotor D n := fun h =>
    hc ((rotor_cop D n).symm.of_dvd_left h)
  simp_rw [fun n => bit_off (e n),sum_const_zero]
  positivity

lemma constrained_period (h0 : 0 < d) (hd : q ∣ d) (D j z : ℕ) :
    ∀ m n, m ≡ n [MOD d] →
      constrained d D q j z m = constrained d D q j z n := by
  intro m n h
  have g := rotor_mod h D
  simp only [constrained,g.dvd_iff hd,rootC_congr h0 (((g.mul_right j).mul_right z).dvd)]

lemma constrained_shift (d D q j z n : ℕ) :
    constrained d D q j z (q+n) = rootC d ↑(D*q*j*z) * constrained d D q j z n := by
  have e : rotor D (q+n) = D*q+rotor D n := by unfold rotor;ring
  simp only [constrained,e,Nat.dvd_add_right (dvd_mul_left q D)]
  split
  · rw [add_mul,add_mul,Nat.cast_add,rootC_add]
  simp

lemma constrained_zero (h0 : 0 < d) (hd : q ∣ d)
    (hj : d.Coprime j) (h : ¬ (d/q) ∣ D*z) :
    ∑ n ∈ range d, constrained d D q j z n = 0 := by
  have e := sum_shift_index _ d (constrained_period h0 hd D j z) q
  simp_rw [constrained_shift,← mul_sum] at e
  have he := mul_eq_zero.mp (show (rootC d ↑(D*q*j*z)-1) *
      (∑ n ∈ range d, constrained d D q j z n) = 0 from by rw [sub_mul,e,one_mul,sub_self])
  refine he.resolve_left fun g => h ?_
  have h1 : d ∣ D*q*j*z := Int.natCast_dvd_natCast.mp ((rootC_one h0 _).mp (sub_eq_zero.mp g))
  rw [show D*q*j*z = j*(q*(D*z)) by ring] at h1
  have h2 := hj.dvd_of_dvd_mul_left h1
  conv_lhs at h2 => rw [← Nat.mul_div_cancel' hd]
  exact Nat.dvd_of_mul_dvd_mul_left (Nat.pos_of_dvd_of_pos hd h0) h2

lemma constrained_norm (h0 : 0 < d) (hd : q ∣ d) (hj : d.Coprime j) (D z : ℕ) :
    ‖∑ n ∈ range d, constrained d D q j z n‖ ≤
      ((d/q:ℕ):ℝ)*bit ((d/q) ∣ D*z) := by
  by_cases h : d/q ∣ D*z
  · have hq := Nat.pos_of_dvd_of_pos hd h0
    rw [bit_on h,mul_one,Nat.cast_div hd (by positivity)]
    apply (norm_sum_le ..).trans
    apply le_trans _ (rotor_size hq hd D)
    refine sum_le_sum fun n _ => ?_
    by_cases e : q ∣ rotor D n <;> simp [constrained,e,bit,rootC_norm]
  rw [bit_off h,constrained_zero h0 hd hj h,norm_zero,mul_zero]

lemma waves_block (h0 : 0 < d) (hd : q ∣ d) (hj : d.Coprime j)
    (hD : 0 < D) (Z : ℕ) :
    ‖∑ n ∈ range d, (if q ∣ rotor D n then waves d (rotor D n*j) Z else 0)‖ ≤
      (D:ℝ)*Z := by
  have e (n : ℕ) : (if q ∣ rotor D n then waves d (rotor D n*j) Z else 0) =
      ∑ z ∈ Icc 1 Z, constrained d D q j z n := by
    by_cases g : q ∣ rotor D n <;> simp [g,waves,constrained]
  simp_rw [e]
  rw [sum_comm]
  apply le_trans (norm_sum_le ..)
  apply le_trans (sum_le_sum fun z _ => constrained_norm h0 hd hj D z)
  rw [← mul_sum]
  have hn := Nat.div_pos (Nat.le_of_dvd h0 hd) (Nat.pos_of_dvd_of_pos hd h0)
  exact (le_div_iff₀' (by positivity)).mp (multiple_prefix hD hn Z)

end Runner
