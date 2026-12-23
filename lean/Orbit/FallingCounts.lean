import Orbit.Population

noncomputable section
open Finset
namespace Runner
namespace Trio.World
variable {A : World} {s x : ℝ} {a b c : Hue} {i j : ℕ}

lemma tag_unique (u : A.tag s i x a) (v : A.tag s i x b) : a = b := by
  cases a <;> cases b <;> simp_all [tag]

lemma kept_spec (h : A.kept s i a x ≠ 0) : A.keep s i x ∧ A.tag s i x a :=
  of_not_not fun g => h (bit_off g)

lemma kept_value (h : A.kept s i a x ≠ 0) (b : Hue) :
    A.kept s i b x = bit (a=b) := by
  obtain ⟨hu,hv⟩ := kept_spec h
  by_cases e : a=b
  · subst b
    rw [bit_on (Eq.refl a)]
    exact bit_on ⟨hu,hv⟩
  exact (bit_off fun g => e (tag_unique hv g.2)).trans (bit_off e).symm

lemma erase_color {I : Finset ℕ} (hi : i ∈ I)
    (h : A.kept s i a x ≠ 0) (b : Hue) :
    (∑ j ∈ I, A.kept s j b x)-bit (a=b) = ∑ j ∈ I.erase i, A.kept s j b x := by
  exact sub_eq_iff_eq_add.mpr ((sum_erase_add (f:=fun j => A.kept s j b x) I hi).symm.trans
    (congrArg (_ + ·) (kept_value h b)))

lemma count₂ (A : World) (s x : ℝ) (a b : Hue) :
    factor₂ (A.population s x) a b = ∑ i ∈ A.S, ∑ j ∈ A.S.erase i,
      A.kept s i a x * A.kept s j b x := by
  rw [factor₂,population,sum_mul]
  refine sum_congr rfl fun i hi => ?_
  rw [← mul_sum]
  by_cases h : A.kept s i a x = 0
  · rw [h,zero_mul,zero_mul]
  rw [population,erase_color hi h b]

lemma count₃ (A : World) (s x : ℝ) (a b c : Hue) :
    factor₃ (A.population s x) a b c = ∑ i ∈ A.S, ∑ j ∈ A.S.erase i,
      ∑ l ∈ (A.S.erase i).erase j, A.kept s i a x * A.kept s j b x * A.kept s l c x := by
  rw [factor₃,count₂,sum_mul]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_mul]
  refine sum_congr rfl fun j hj => ?_
  rw [← mul_sum,population]
  by_cases h : A.kept s i a x = 0
  · rw [h,zero_mul,zero_mul,zero_mul]
  by_cases g : A.kept s j b x = 0
  · rw [g,mul_zero,zero_mul,zero_mul]
  rw [erase_color hi h c,erase_color hj g c]

end Trio.World
end Runner
