import Orbit.PairedHit

noncomputable section
open Finset
namespace Runner
namespace Trio

variable {S : Finset ℕ} {n d : ℕ} {u x : ℝ}
def mesh (x : ℝ) (d i : ℕ) := x+i/(d:ℝ)
def gridSum (n : ℕ) (f : Signal) (x : ℝ) := ∑ i ∈ range n, f (mesh x n i)

lemma lift_bound (hd : 0 < d) (x u : ℝ) {i : ℕ} (hi : i ∈ range d)
    (g : wrap (n*mesh x d i-u) ≤ (n:ℝ)/d) :
    n*x-u-n ≤ (residual n u (mesh x d i):ℝ) ∧
    (residual n u (mesh x d i):ℝ) ≤ n*x-u+2*n := by
  change |n*mesh x d i-u-(residual n u (mesh x d i):ℝ)| ≤ _ at g
  have h1 := abs_le.mp g
  have hp := Nat.cast_pos (α:=ℝ) |>.mpr hd
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have h2 : (n:ℝ)/d ≤ n := div_le_self (by positivity) hd1
  have h3 := show (i:ℝ)/d < 1 from (div_lt_one hp).mpr (Nat.cast_lt.mpr (mem_range.mp hi))
  have h4 := mul_le_mul_of_nonneg_left h3.le (Nat.cast_nonneg n)
  have h5 := show 0 ≤ (n:ℝ)*(i/(d:ℝ)) by positivity
  rw [mesh,mul_add] at h1
  unfold mesh
  constructor <;> linarith

lemma per_lift (hn : 0 < n) (hd : 0 < d) (x u : ℝ) (z : ℤ)
    (h : ∀ i ∈ S, wrap (n*mesh x d i-u) ≤ (n:ℝ)/d ∧ residual n u (mesh x d i) = z) :
    (S.card:ℝ) ≤ 3 := by
  let c := (u+z-n*x)*d/n
  have e : (S.image (fun i : ℕ => (i:ℤ))).card = S.card :=
    card_image_of_injective _ Int.ofNat_injective
  rw [← e]
  refine (integer_count (show c-1 ≤ c+1 by linarith) ?_).trans (by linarith)
  intro j hj
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
  have a : |n*mesh x d i-u-(residual n u (mesh x d i):ℝ)| ≤ n/(d:ℝ) := (h i hi).1
  rw [(h i hi).2,mesh,abs_le] at a
  unfold c
  push_cast
  obtain ⟨hu,hv⟩ := a
  field_simp at hu hv ⊢
  constructor <;> linarith

lemma grid_pulse (hn : 0 < n) (hd : 0 < d) (u x : ℝ) :
    gridSum d (pulseAt n u (n/d)) x ≤ 12*n := by
  let f := fun i => residual n u (mesh x d i)
  let T := (range d).filter (fun i => wrap (n*mesh x d i-u) ≤ (n:ℝ)/d)
  have hu : ((T.image f).card:ℝ) ≤ 4*n := by
    refine (integer_count (show n*x-u-n ≤ n*x-u+2*n by
      linarith [show (1:ℝ) ≤ n by exact_mod_cast hn]) ?_).trans ?_
    · intro z hz
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
      obtain ⟨g,h⟩ := mem_filter.mp hi
      exact lift_bound hd x u g h
    linarith [show (1:ℝ) ≤ n by exact_mod_cast hn]
  have he : gridSum d (pulseAt n u (n/d)) x = ∑ _i ∈ T, (1:ℝ) := by
    unfold gridSum pulseAt
    rw [sum_bit,sum_const,nsmul_eq_mul,mul_one]
  rw [he,← sum_fiberwise_of_maps_to (fun i hi => mem_image_of_mem f hi)]
  refine le_trans (b:=∑ _z ∈ T.image f, (3:ℝ)) (sum_le_sum ?_) ?_
  · intro z _
    rw [sum_const,nsmul_eq_mul,mul_one]
    refine per_lift hn hd x u z ?_
    intro i g
    exact ⟨(mem_filter.mp (mem_filter.mp g).1).2,(mem_filter.mp g).2⟩
  rw [sum_const,nsmul_eq_mul]
  linarith

end Trio
end Runner
