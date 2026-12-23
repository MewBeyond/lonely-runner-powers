import Orbit.Base

/-! Use a binary splitting of ordered factors. Natural-number recursion
keeps the definition and both defining equations in the kernel. -/

noncomputable section
open Finset
namespace Runner
namespace Trio

/-- An injection carrying one nonnegative weight to a larger one. -/
lemma charge {α β : Type*} {s : Finset α} {t : Finset β} {f : α → ℝ} {g : β → ℝ}
    (j : α → β) (hj : ∀ a ∈ s, j a ∈ t) (hi : Set.InjOn j ↑s)
    (h : ∀ a ∈ s, f a ≤ g (j a)) (hn : ∀ b ∈ t, 0 ≤ g b) :
    ∑ a ∈ s, f a ≤ ∑ b ∈ t, g b := by
  classical
  refine (sum_le_sum h).trans ?_
  rw [← sum_image hi]
  exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hj) fun b hb _ => hn b hb

/-- Ordered factorizations into 2^d factors, for positive inputs. -/
def trees (d : ℕ) : ℕ → ℝ :=
  Nat.rec (motive := fun _ => ℕ → ℝ) (fun _ => 1)
    (fun _ f n => ∑ a ∈ n.divisors, f a * f (n/a)) d

lemma trees_zero (n : ℕ) : trees 0 n = 1 := rfl

lemma trees_succ (d n : ℕ) :
    trees (d+1) n = ∑ a ∈ n.divisors, trees d a * trees d (n/a) := rfl

lemma trees_nn (d n : ℕ) : 0 ≤ trees d n := by
  induction d generalizing n with
  | zero => rw [trees_zero];norm_num
  | succ d ih =>
    rw [trees_succ]
    exact sum_nonneg fun _ _ => mul_nonneg (ih _) (ih _)

variable {x y n : ℕ}

lemma split_pair (hx : 0<x) (hy : 0<y) (h : n ∈ (x*y).divisors) :
    ∃ a : ℕ × ℕ, a ∈ x.divisors ×ˢ y.divisors ∧ a.1*a.2=n := by
  obtain ⟨b,c,hb,hc,e⟩ := Nat.dvd_mul.mp (Nat.mem_divisors.mp h).1
  exact ⟨(b,c),mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hb,hx.ne'⟩,
    Nat.mem_divisors.mpr ⟨hc,hy.ne'⟩⟩,e⟩
lemma quotient_pos (h : n ∈ x.divisors) : 0 < x/n :=
  Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp h).2)
    (Nat.mem_divisors.mp h).1) (Nat.pos_of_mem_divisors h)

lemma trees_submul (d : ℕ) (hx : 0<x) (hy : 0<y) :
    trees d (x*y) ≤ trees d x * trees d y := by
  induction d generalizing x y with
  | zero => simp [trees_zero]
  | succ d ih =>
    let f := fun n (e : ℕ) => trees d e * trees d (n/e)
    let g := fun p : ℕ × ℕ => f x p.1 * f y p.2
    have e : trees (d+1) x * trees (d+1) y =
        ∑ p ∈ x.divisors ×ˢ y.divisors, g p := by
      rw [sum_product,trees_succ,trees_succ,sum_mul]
      exact sum_congr rfl fun _ _ => mul_sum ..
    rw [e,trees_succ]
    choose! j hj he using fun n (h : n ∈ (x*y).divisors) => split_pair hx hy h
    refine charge j hj (fun a ha b hb e => (he a ha).symm.trans
      ((congrArg (fun p : ℕ × ℕ => p.1*p.2) e).trans (he b hb))) ?_ ?_
    · intro a ha
      obtain ⟨hu,hv⟩ := mem_product.mp (hj _ ha)
      have h1 := ih (Nat.pos_of_mem_divisors hu) (Nat.pos_of_mem_divisors hv)
      have h2 := ih (quotient_pos hu) (quotient_pos hv)
      rw [Nat.div_mul_div_comm (Nat.mem_divisors.mp hu).1 (Nat.mem_divisors.mp hv).1,he _ ha] at h2
      rw [he _ ha] at h1
      exact (mul_le_mul h1 h2 (trees_nn ..) (mul_nonneg (trees_nn ..) (trees_nn ..))).trans_eq
        (by unfold g f;ring)
    exact fun _ _ => mul_nonneg (mul_nonneg (trees_nn ..) (trees_nn ..))
      (mul_nonneg (trees_nn ..) (trees_nn ..))

end Trio
end Runner
