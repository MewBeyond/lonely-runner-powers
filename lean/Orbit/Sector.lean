import Orbit.Screen

noncomputable section
open Finset
namespace Runner

/-- Invariance under the permitted index permutations. -/
structure Stable {A : Type*} (D N : ℕ) (f : ℕ → A) : Prop where
  congr : ∀ i j, i ≡ j [MOD N] → f i = f j
  perm : ∀ t, N.Coprime (rotor D t) → ∀ i, f (rotor D t*i) = f i

variable {N d D n : ℕ} {f : ℕ → ℂ}

lemma sector_shift (hN : 0 < N) (hf : Stable D N f)
    (hn : n ∈ actions D d) (Z : ℕ) :
    ∑ i ∈ exactOrder N d, f i * waves N i Z =
      ∑ i ∈ exactOrder N d, f i * waves d (rotor D n * red i N) Z := by
  obtain ⟨t,hc,he⟩ := lift_rotor hN (mem_filter.mp hn).2
  have h := sum_order_mult (fun i => f i * waves N i Z) d hN
    (fun i j e => congrArg₂ (· * ·) (hf.congr i j e) (waves_congr hN e _)) hc
  refine h.symm.trans (sum_congr rfl fun i g => ?_)
  have e := (mem_filter.mp g).2
  dsimp only
  rw [hf.perm t hc,waves_reduce hN,e]
  exact congrArg _ (waves_congr (e ▸ red_pos hN _) ((rotor_mod he D).mul_right _) _)

def sectorCost (D Z d : ℕ) := (tauDiv d)^2 * D * min (Z:ℝ) d / d

lemma sector_bound (hN : 0 < N) (hf : Stable D N f)
    (hd : 1 < d) (hD : 0 < D) (Z : ℕ) :
    ‖∑ i ∈ exactOrder N d, f i * waves N i Z‖ ≤
      ∑ i ∈ exactOrder N d, ‖f i‖ * sectorCost D Z d := by
  let F := ∑ i ∈ exactOrder N d, f i * waves N i Z
  have h0 : 0 < d := by omega
  have e : ((actions D d).card:ℂ)*F =
      ∑ i ∈ exactOrder N d, f i *
        ∑ n ∈ actions D d, waves d (rotor D n * red i N) Z := by
    rw [← nsmul_eq_mul,← sum_const]
    simp_rw [mul_sum]
    rw [sum_comm (s:=exactOrder N d)]
    exact sum_congr rfl fun _ g => sector_shift hN hf g _
  have ht := norm_sum_le (exactOrder N d)
    (fun i => f i * ∑ n ∈ actions D d, waves d (rotor D n * red i N) Z)
  rw [← e,norm_mul,Complex.norm_natCast] at ht
  have hu := le_trans ht (sum_le_sum (g:=fun i => ‖f i‖*(tauDiv d * (D:ℝ)*min (Z:ℝ) d))
    fun i g => by
      rw [norm_mul]
      have hj := red_cop hN i
      rw [(mem_filter.mp g).2] at hj
      exact mul_le_mul_of_nonneg_left (rotor_bound hd hj hD Z) (norm_nonneg _))
  have hp := tauDiv_pos h0
  have he := mul_le_mul_of_nonneg_right (actions_large h0 D) (norm_nonneg F)
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < d)
  apply le_trans he
  rw [mul_assoc]
  apply le_trans (mul_le_mul_of_nonneg_left hu hp.le)
  rw [mul_sum,mul_sum]
  refine sum_le_sum fun i _ => ?_
  unfold sectorCost
  field_simp
  exact le_of_eq (by ring)

lemma red_top (hN : 0 < N) (n : ℕ) (h : n ∈ (range N).erase 0) :
    red N n ∈ Icc 2 N := by
  obtain ⟨hne,hn⟩ := mem_erase.mp h
  refine mem_Icc.mpr ⟨?_,Nat.le_of_dvd hN (red_dvd ..)⟩
  have hg := red_pos hN n
  by_contra! g
  have h1 : red N n = 1 := by omega
  have hd := (order_spec hN n 1).mpr (dvd_of_eq h1)
  rw [mul_one] at hd
  exact (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hne) (mem_range.mp hn)) hd

lemma sector_split {A : Type*} [AddCommMonoid A] (hN : 0 < N) (g : ℕ → A) :
    ∑ d ∈ Icc 2 N, ∑ i ∈ exactOrder N d, g i = ∑ i ∈ (range N).erase 0, g i := by
  rw [← sum_fiberwise_of_maps_to (red_top hN) g]
  refine sum_congr rfl fun d hd => ?_
  congr 1
  ext i
  simp only [exactOrder,mem_filter,mem_erase]
  refine ⟨fun h => ⟨⟨?_,h.1⟩,h.2⟩,fun h => ⟨h.1.2,h.2⟩⟩
  rintro rfl
  have he : red N 0 = 1 := by simp [red,Nat.div_self hN]
  exact (show 1 < d from (mem_Icc.mp hd).1).ne (he.symm.trans h.2)

lemma stable_bound (hN : 0 < N) (hf : Stable D N f)
    (hD : 0 < D) (Z : ℕ) :
    ‖∑ i ∈ (range N).erase 0, f i * waves N i Z‖ ≤
      ∑ i ∈ range N, ‖f i‖ * sectorCost D Z (red N i) := by
  let g := fun i => ‖f i‖ * sectorCost D Z (red N i)
  have h : (∑ i ∈ (range N).erase 0, g i) ≤ ∑ i ∈ range N, g i := by
    refine sum_le_sum_of_subset_of_nonneg (erase_subset ..) fun i _ _ => ?_
    unfold g sectorCost
    positivity
  apply le_trans _ h
  rw [← sector_split hN,← sector_split hN g]
  apply le_trans (norm_sum_le ..)
  refine sum_le_sum fun d hd => (sector_bound hN hf (mem_Icc.mp hd).1 hD Z).trans ?_
  exact (sum_congr rfl fun i hi => by
    unfold g;rw [(mem_filter.mp hi).2]).le

end Runner
