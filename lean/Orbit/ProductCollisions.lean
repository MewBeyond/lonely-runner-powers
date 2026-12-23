import Orbit.FiberCounts

noncomputable section
open Finset
namespace Runner
namespace Trio

variable {α : Type*} {s : Finset α} {S : Finset ℕ} {f : α → ℕ} {x y z d : ℕ}

def pairings (s : Finset α) (f : α → ℕ) (x y : ℕ) :=
  meetings s s (fun i => x * f i) (fun i => y * f i)

lemma pairings_diagonal (s : Finset α) (f : α → ℕ) (hx : 0 < x) :
    pairings s f x x = meetings s s f f := by
  simp only [pairings,meetings,mul_right_inj' hx.ne']

lemma pairings_le (s : Finset α) (f : α → ℕ) (hx : 0 < x) (hy : 0 < y) :
    pairings s f x y ≤ meetings s s f f := by
  have hg : 2*pairings s f x y ≤ pairings s f x x + pairings s f y y := meetings_cost ..
  rw [pairings_diagonal s f hx,pairings_diagonal s f hy] at hg
  linarith

def meet (f : α → ℕ) (x y : ℕ) (p : α × α) : ℝ :=
  if x*f p.1=y*f p.2 then 1 else 0

lemma pairing_sum (s : Finset α) (f : α → ℕ) (x y : ℕ) :
    pairings s f x y = ∑ p ∈ s ×ˢ s, meet f x y p := by rw [sum_product];rfl

lemma pivot_charge (hf : ∀ i ∈ s, 0 < f i) (S : Finset ℕ) (y z : ℕ)
    (p q : α × α) (hp : p ∈ s ×ˢ s) :
    ∑ x ∈ S, meet f x y p * meet f x z q ≤
      meet (twice f) y z ((p.2,q.1),(q.2,p.1)) := by
  have h (x t : ℕ) (g : x*f p.1=y*f p.2) (e : t ≠ x) : meet f t y p = 0 :=
    if_neg fun r => e (Nat.eq_of_mul_eq_mul_right (hf _ (mem_product.mp hp).1) (r.trans g.symm))
  by_cases hu : ∃ x ∈ S, x*f p.1=y*f p.2
  · obtain ⟨x,hx,e⟩ := hu
    rw [sum_eq_single_of_mem x hx (fun t _ g => by rw [h x t e g,zero_mul])]
    by_cases v : x*f q.1=z*f q.2
    · have r : y*(f p.2*f q.1) = z*(f q.2*f p.1) := by
        rw [← mul_assoc,← mul_assoc,← e,← v]
        ring
      simp only [meet,twice,if_pos e,if_pos v,if_pos r,mul_one,le_refl]
    rw [show meet f x z q=0 from if_neg v,mul_zero]
    unfold meet;split <;> norm_num
  rw [sum_eq_zero (fun t ht => by rw [show meet f t y p = 0 from if_neg fun e => hu ⟨t,ht,e⟩,
    zero_mul])]
  unfold meet;split <;> norm_num

lemma pivot_bound (hf : ∀ i ∈ s, 0 < f i) (S : Finset ℕ) (y z : ℕ) :
    ∑ x ∈ S, pairings s f x y * pairings s f x z ≤
      pairings (s ×ˢ s) (twice f) y z := by
  let P := s ×ˢ s
  let J := fun p : (α × α) × α × α => ((p.1.2,p.2.1),(p.2.2,p.1.1))
  let F := fun x (p : (α × α) × α × α) => meet f x y p.1*meet f x z p.2
  have he (x : ℕ) : pairings s f x y * pairings s f x z = ∑ p ∈ P ×ˢ P, F x p := by
    rw [pairing_sum,pairing_sum,sum_mul_sum,sum_product P P]
  simp_rw [he]
  rw [sum_comm,pairing_sum]
  refine charge J ?_ ?_ ?_ ?_
  · intro p hp
    simp only [mem_product,P] at hp
    exact mem_product.mpr ⟨mem_product.mpr ⟨hp.1.2,hp.2.1⟩,mem_product.mpr ⟨hp.2.2,hp.1.1⟩⟩
  · rintro ⟨⟨a,b⟩,c,e⟩ _ ⟨⟨u,v⟩,w,k⟩ _ g
    simpa only [J,Prod.mk.injEq,and_comm,and_assoc,and_left_comm] using g
  · exact fun _ hp => pivot_charge hf S _ _ _ _ (mem_product.mp hp).1
  intro p _
  unfold meet
  split <;> norm_num

end Trio
end Runner
