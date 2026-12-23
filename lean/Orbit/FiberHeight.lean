import Orbit.MomentIteration
import Orbit.HeightWindow

noncomputable section
open Finset
namespace Runner
namespace Trio

variable {S : Finset ℕ} {T : ℕ}

def fiberGrid (S : Finset ℕ) (T : ℕ) :=
  (S ×ˢ S ×ˢ (Icc 1 T : Finset ℕ) ×ˢ (Icc 1 T : Finset ℕ) ×ˢ (Icc 1 T : Finset ℕ)).filter
    fun u =>
      let ratios := u.2.2
      u.1*ratios.1=u.2.1*ratios.2.1

lemma grid_count (S : Finset ℕ) (T : ℕ) :
    ((fiberGrid S T).card:ℝ) = counts S (Icc 1 T) id * T := by
  unfold fiberGrid
  rw [← sum_boole]
  unfold counts pairings meetings
  simp only [sum_product,id_eq,sum_mul]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun a _ =>
    sum_congr rfl fun b _ => ?_
  change (∑ _c ∈ Icc 1 T, if x*a=y*b then (1:ℝ) else 0) = _
  rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel,mul_comm]

lemma section_grid (hs : PosSet S) (T : ℕ) : (sectionSet S T).card ≤ (fiberGrid S T).card := by
  let f := fun u : Cell => (u.1,u.2.1,(lowered u).2.1,(lowered u).1,(lowered u).2.2)
  refine card_le_card_of_injOn f ?_ ?_
  · intro u hu
    have h1 := mem_project.mp (section_iff.mp hu).1
    have h2 := mem_project.mp (section_box hs hu)
    refine mem_filter.mpr ⟨mem_product.mpr ⟨h1 .x,mem_product.mpr ⟨h1 .y,mem_product.mpr
      ⟨h2 .y,mem_product.mpr ⟨h2 .x,h2 .z⟩⟩⟩⟩,?_⟩
    have h3 : gcd₃ u * (lowered u).1 = u.1 := congrArg Prod.fst (scale_lowered u)
    have h4 : gcd₃ u * (lowered u).2.1 = u.2.1 :=
      congrArg (fun p : Cell => p.2.1) (scale_lowered u)
    dsimp only [f]
    rw [← h3,← h4];ring
  intro u hu v _ e
  simp only [f,Prod.mk.injEq] at e
  obtain ⟨first,-,ry,rx,rz⟩ := e
  exact section_inj hs (section_iff.mp hu).1 first (Prod.ext rx (Prod.ext ry rz))

theorem fiber_count (hs : PosSet S) (d T : ℕ) :
    ((sectionSet S T).card:ℝ)^(2^d:ℕ) ≤
      (S.card:ℝ)^(2^d+1:ℕ) * ((T:ℝ)^2*(1+Real.log T:ℝ)^((2^d:ℕ)-1))^(2^d:ℕ) := by
  have hh := iterate_counts d hs (start_model T)
  simp only [id_eq,zero_add] at hh
  have h := pow_le_pow_left₀ (sum_nonneg fun _ _ => trees_nn ..) (total_trees d T) (2^d)
  have h1 := hh.trans (mul_le_mul_of_nonneg_left h (by positivity))
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (section_grid hs T))
    (2^d)).trans ?_
  rw [grid_count,mul_pow]
  exact (mul_le_mul_of_nonneg_right h1 (pow_nonneg (Nat.cast_nonneg T) (2^d))).trans_eq (by
    rw [mul_assoc,← mul_pow];congr 2;ring)

end Trio
end Runner
