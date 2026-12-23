import Orbit.Solid
import Orbit.WidthIneq

noncomputable section
open Finset
namespace Runner

lemma sum_bit {ι : Type*} (S : Finset ι) (P : ι → Prop) [DecidablePred P] :
    ∑ i ∈ S, bit (P i) = ((S.filter P).card:ℝ) := by
  simpa using (show ∑ i ∈ S, bit (P i) * 1 = ((S.filter P).card:ℝ) by
    simp_rw [bit_mul];exact sum_boole _ _)

lemma colored {ι : Type*} [DecidableEq ι] {S T : Finset ι} {g : ι → ι}
    (h : ∀ i ∈ S, g i ∈ T) :
    (S.card:ℝ)^2 ≤ T.card * ∑ i ∈ S, ∑ j ∈ S, bit (g j = g i) := by
  let M := fun y => ((S.filter fun v => g v = y).card:ℝ)
  have h0 := sum_fiberwise_of_maps_to h (fun _ => (1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at h0
  have h1 : ∑ i ∈ S, M (g i) = ∑ y ∈ T, M y ^ 2 := by
    rw [← sum_fiberwise_of_maps_to h (fun i => M (g i))]
    apply sum_congr rfl
    intro y hy
    rw [sq]
    trans ∑ _i ∈ S.filter (fun i => g i = y), M y
    · exact sum_congr rfl fun i hi => congrArg M (mem_filter.mp hi).2
    rw [sum_const,nsmul_eq_mul]
  have h2 := sum_mul_sq_le_sq_mul_sq T (fun _ => (1:ℝ)) M
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at h2
  change ∑ y ∈ T, M y = S.card at h0
  rw [h0,← h1] at h2
  simp_rw [sum_bit]
  exact h2

def shade (j v : ℕ) := Nat.log 2 v % (j+1)
variable {j v w : ℕ}

lemma same_lower (hv : 0 < v) (hw : 0 < w)
    (h : Nat.log 2 v ≤ Nat.log 2 w) (g : shade j v = shade j w) :
    (v ≤ 2*w ∧ w ≤ 2*v) ∨ v * 2^j < w := by
  have l := Nat.pow_log_le_self 2 hv.ne'
  have u := Nat.pow_log_le_self 2 hw.ne'
  have a := Nat.lt_pow_succ_log_self (by decide : 1 < (2:ℕ)) v
  have b := Nat.lt_pow_succ_log_self (by decide : 1 < (2:ℕ)) w
  rcases h.eq_or_lt with e|e
  · left
    rw [pow_succ,e] at a
    rw [pow_succ] at b
    rw [e] at l
    omega
  right
  have hg : j+1 ∣ Nat.log 2 w - Nat.log 2 v := (Nat.modEq_iff_dvd' h).mp g
  have h0 := Nat.le_of_dvd (Nat.sub_pos_of_lt e) hg
  exact (Nat.mul_lt_mul_of_pos_right a (by positivity : 0 < (2:ℕ)^j)).trans_le
    ((pow_add ..).symm.le.trans ((Nat.pow_le_pow_right (by decide) (by omega)).trans u))

lemma same_shade (hv : 0 < v) (hw : 0 < w) (g : shade j v = shade j w) :
    (v ≤ 2*w ∧ w ≤ 2*v) ∨ v * 2^j < w ∨ w * 2^j < v := by
  rcases le_total (Nat.log 2 v) (Nat.log 2 w) with e|e
  · exact (same_lower hv hw e g).imp id Or.inl
  exact (same_lower hw hv e g.symm).imp And.symm Or.inr

def remote (k : ℝ) (j v w : ℕ) := co v w ≤ 3*k ∧ co w v ≤ 3*k/2^j
instance (k : ℝ) (j v w : ℕ) : Decidable (remote k j v w) := by unfold remote;infer_instance

def far (k : ℝ) (j : ℕ) (S : Finset ℕ) := (S ×ˢ S).filter (fun e => remote k j e.1 e.2)

variable {k h : ℝ} {S : Finset ℕ}

lemma into_remote (hk : 0 < k) (hw : 0 < w)
    (ha : peak k v w < 3/2) (hl : w * 2^j < v) : remote k j v w := by
  rw [peak,div_lt_iff₀ (by positivity)] at ha
  have hp : co v w ≤ 3*k := by linarith [co_pos hw v]
  refine ⟨hp,?_⟩
  have h : (w:ℝ)*2^j < v := by exact_mod_cast hl
  have he := mul_lt_mul_of_pos_left h (co_pos hw v)
  rw [← co_cross v w] at he
  rw [le_div_iff₀ (by positivity)]
  exact le_trans (le_of_mul_le_mul_left
    (by linarith only [he] : (w:ℝ)*(co w v*2^j) ≤ w * co v w)
    (Nat.cast_pos.mpr hw)) hp

lemma color_dichotomy (hk : 0 < k) (hh : 0 < h) (hv : 0 < v) (hw : 0 < w)
    (hv' : cap h v = 1) (hw' : cap h w = 1) (j : ℕ) :
    bit (shade j w = shade j v) ≤
      64/5*k^2*paid k h v w + bit (remote k j v w) + bit (remote k j w v) := by
  have hn : 0 ≤ 64/5*k^2*paid k h v w := mul_nonneg (by positivity) (paid_nn hk hh hv hw)
  have hn' := bit_nn (remote k j v w)
  have hn'' := bit_nn (remote k j w v)
  by_cases h : shade j w = shade j v
  · rw [bit_on h]
    rcases lt_or_ge (peak k v w) (3/2) with ha|ha
    · rcases same_shade hv hw h.symm with h|h|h
      · linarith [solid_pair hk hh hv hw hv' hw' (.inl h)]
      · rw [bit_on (into_remote hk hv (by rwa [peak,add_comm]) h)];linarith
      rw [bit_on (into_remote hk hw ha h)];linarith
    linarith [solid_pair hk hh hv hw hv' hw' (.inr ha)]
  rw [bit_off h];linarith

lemma remote_count (k : ℝ) (j : ℕ) (S : Finset ℕ) :
    ∑ v ∈ S, ∑ w ∈ S, bit (remote k j v w) = (far k j S).card := by
  rw [far,← sum_bit, sum_product]

lemma Midway.color_count (M : Midway k h S) (j : ℕ) :
    ((solid h S).card:ℝ)^2 ≤ (j+1:ℝ) *
      (64/5*k^2*blockTax k h (solid h S) + 2*(far k j (solid h S)).card) := by
  let L := solid h S
  have a := colored (S:=L) (T:=range (j+1)) (g:=shade j)
    (fun i _ => mem_range.mpr (Nat.mod_lt _ (by omega)))
  rw [card_range,Nat.cast_add,Nat.cast_one] at a
  refine a.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have g := sum_le_sum (s:=L) (fun v hv => sum_le_sum (s:=L) (fun w hw =>
    color_dichotomy M.kpos M.width (M.pos v (mem_filter.mp hv).1)
      (M.pos w (mem_filter.mp hw).1) (mem_filter.mp hv).2 (mem_filter.mp hw).2 j))
  simp only [sum_add_distrib,← mul_sum,remote_count] at g
  rw [sum_comm (f:=fun v w => bit (remote k j w v)),remote_count] at g
  unfold blockTax
  exact g.trans (le_of_eq (by unfold L;ring))

end Runner
