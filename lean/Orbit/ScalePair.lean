import Orbit.WindowBound
import Orbit.DenseExtract

noncomputable section
open Finset
namespace Runner

variable {i j v w d b : ℕ} {S : Finset ℕ} {k Z : ℝ}

lemma high_pos (hv : 0 < v) (w : ℕ) : 0 < high v w :=
  (red_pos hv w).trans_le (le_max_left ..)

lemma red_scale (hd : 0 < d) (i j : ℕ) : red (d*i) (d*j) = red i j := by
  rw [red,red,Nat.gcd_mul_left,Nat.mul_div_mul_left _ _ hd]

lemma high_scale (hd : 0 < d) (i j : ℕ) : high (d*i) (d*j) = high i j := by
  rw [high,high,red_scale hd,red_scale hd]

lemma divide_red (hv : 0 < v) (hd : d ∣ red v w) :
    red (v/d) w = red v w/d ∧ red w (v/d) = red w v := by
  have he : v/d = v.gcd w*(red v w/d) := by
    rw [← Nat.mul_div_assoc _ hd,mul_comm,red_mul]
  have hg : w = v.gcd w*red w v := by rw [mul_comm,red_mul']
  have hp := Nat.gcd_pos_of_pos_left w hv
  have hc := (red_cop hv w).of_dvd_left (Nat.div_dvd_of_dvd hd)
  rw [he]
  constructor
  · conv_lhs => rhs;rw [hg]
    rw [red_scale hp,red,hc.gcd_eq_one,Nat.div_one]
  conv_lhs => lhs;rw [hg]
  rw [red_scale hp,red,hc.symm.gcd_eq_one,Nat.div_one]

def column (k Z : ℝ) (S : Finset ℕ) (d : ℕ) :=
  (lowPairs k Z S).filter (fun e => d ∣ red e.1 e.2)

def contract (d : ℕ) (e : ℕ × ℕ) := (e.1/d,e.2)

lemma column_inj (k Z : ℝ) (S : Finset ℕ) (d : ℕ) :
    Set.InjOn (contract d) ↑(column k Z S d) := by
  rintro ⟨i,j⟩ h ⟨i',j'⟩ g e
  have h1 := dvd_trans (mem_filter.mp h).2 (red_dvd ..)
  have h2 := dvd_trans (mem_filter.mp g).2 (red_dvd ..)
  obtain ⟨a,rfl⟩ := Prod.mk.inj e
  change i/d = i'/d at a
  have hi : i = i' := (Nat.mul_div_cancel' h1).symm.trans
    ((congrArg (d*·) a).trans (Nat.mul_div_cancel' h2))
  rw [hi]

lemma column_box (hs : PosSet S) (hd : 0 < d) :
    inBox 1 (k*Z/d) (k*Z) ((column k Z S d).image (contract d)) := by
  intro e h
  obtain ⟨⟨i,j⟩,hg,rfl⟩ := mem_image.mp h
  obtain ⟨g,hf⟩ := mem_filter.mp hg
  have hi := hs i (mem_product.mp (mem_filter.mp g).1).1
  change d ∣ red i j at hf
  obtain ⟨h1,h2⟩ := divide_red hi hf
  obtain ⟨hl,hu,hr,hv⟩ := lowPairs_box k Z S _ g
  simp only [contract,co,sub_self,zero_mul,h1,h2,Nat.cast_div hf (by positivity :
    (d:ℝ) ≠ 0)]
  exact ⟨by positivity,div_le_div_of_nonneg_right hu (by positivity),Nat.cast_nonneg _,hv⟩

lemma column_count (hs : PosSet S) (hk : 0 < k) (hn : (S.card:ℝ) ≤ k)
    (hz : 0 < Z) (hd : 0 < d) :
    ((column k Z S d).card:ℝ) ≤
      2^22*k^2*Z^(1/2:ℝ)*(d:ℝ)^(-(1/4):ℝ) := by
  let T := (S.image (· / d)).erase 0
  have ht : PosSet T := fun _ h => Nat.pos_of_ne_zero (mem_erase.mp h).1
  have h1 : (T.card:ℝ) ≤ k :=
    le_trans (Nat.cast_le.mpr ((card_le_card (erase_subset ..)).trans card_image_le)) hn
  have hE : (column k Z S d).image (contract d) ⊆ T ×ˢ S := by
    intro e h
    obtain ⟨⟨i,j⟩,hg,rfl⟩ := mem_image.mp h
    obtain ⟨g,hf⟩ := mem_filter.mp hg
    obtain ⟨hi,hj⟩ := mem_product.mp (mem_filter.mp g).1
    have he := Nat.div_pos (Nat.le_of_dvd (hs i hi) (dvd_trans hf (red_dvd ..))) hd
    exact mem_product.mpr ⟨mem_erase.mpr ⟨he.ne',mem_image.mpr ⟨i,hi,rfl⟩⟩,hj⟩
  have h2 := rect_bound ht hs hE h1 hn (by positivity) (by positivity) (column_box hs hd)
  rw [card_image_of_injOn (column_inj ..)] at h2
  apply le_of_pow_le_pow_left₀ (show 4 ≠ 0 by decide) (by positivity)
  apply h2.trans
  simp only [mul_pow,← Real.rpow_mul_natCast (show (0:ℝ) ≤ d by positivity),
    ← Real.rpow_mul_natCast hz.le]
  norm_num [Real.rpow_neg (show (0:ℝ) ≤ d by positivity)]
  exact le_of_eq (by ring)

lemma column_rate (hs : PosSet S) (hk : 0 < k) (hn : (S.card:ℝ) ≤ k)
    (hz : 0 < Z) (hd : 0 < d) :
    (∑ ij ∈ lowPairs k Z S, bit (d ∣ red ij.1 ij.2)) ≤
      2^22*k^2*Z^(1/2:ℝ)*(d:ℝ)^(-(1/4):ℝ) := by
  rw [sum_bit]
  exact column_count hs hk hn hz hd

end Runner
