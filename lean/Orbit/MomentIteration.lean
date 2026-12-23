import Orbit.ProductCollisions
import Orbit.Coordinates

noncomputable section
open Finset
namespace Runner
namespace Trio

variable {α : Type*} {s : Finset α} {S : Finset ℕ} {f : α → ℕ} {d : ℕ}

def counts (S : Finset ℕ) (s : Finset α) (f : α → ℕ) :=
  ∑ x ∈ S, ∑ y ∈ S, pairings s f x y

lemma counts_nn (S : Finset ℕ) (s : Finset α) (f : α → ℕ) : 0 ≤ counts S s f := by
  unfold counts pairings meetings
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> norm_num

lemma square_sum {I : Finset α} (g : α → ℝ) :
    (∑ i ∈ I, g i)^2 ≤ I.card * ∑ i ∈ I, (g i)^2 := by
  simpa using sum_mul_sq_le_sq_mul_sq I (fun _ => (1:ℝ)) g

lemma counts_double (hf : ∀ i ∈ s, 0 < f i) (S : Finset ℕ) :
    counts S s f ^ 2 ≤ S.card * counts S (s ×ˢ s) (twice f) := by
  refine (square_sum (I:=S) (fun x => ∑ y ∈ S, pairings s f x y)).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  let P := S ×ˢ S
  let g := fun x (p : ℕ × ℕ) => pairings s f x p.1 * pairings s f x p.2
  have he (x : ℕ) : (∑ y ∈ S, pairings s f x y)^2 = ∑ p ∈ P, g x p := by
    rw [sq,sum_mul_sum,sum_product]
  simp_rw [he]
  rw [sum_comm,sum_product]
  exact sum_le_sum fun y _ => sum_le_sum fun z _ => pivot_bound hf S y z

lemma counts_terminal (hs : PosSet S) (hf : TreeModel s f d) :
    counts S s f ≤ (S.card:ℝ)^2 * ∑ a ∈ s, trees d (f a) := by
  have hu : meetings s s f f ≤ ∑ a ∈ s, trees d (f a) := by
    rw [meetings_massAt]
    exact sum_le_sum fun i hi => hf.2 _ (hf.1 _ hi)
  refine le_trans (sum_le_sum (s:=S) fun x hx => sum_le_sum (s:=S) fun y hy =>
    (pairings_le s f (hs x hx) (hs y hy)).trans hu) ?_
  rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,sq,mul_assoc]

lemma tree_square (d : ℕ) (hf : ∀ i ∈ s, 0 < f i) :
    ∑ p ∈ s ×ˢ s, trees d (twice f p) ≤ (∑ a ∈ s, trees d (f a))^2 := by
  rw [sum_product,sq,sum_mul_sum]
  exact sum_le_sum fun _ hi => sum_le_sum fun _ hj => trees_submul d (hf _ hi) (hf _ hj)

lemma iterate_counts (n : ℕ) (hs : PosSet S) (hf : TreeModel s f d) :
    counts S s f ^ (2^n:ℕ) ≤ (S.card:ℝ)^(2^n+1:ℕ) *
      (∑ i ∈ s, trees (d+n) (f i)) ^ (2^n:ℕ) := by
  induction n generalizing α s f d with
  | zero => simpa using counts_terminal hs hf
  | succ n ih =>
    let m := (2^n:ℕ)
    have hu := ih hf.pair
    rw [show d+1+n = d+(n+1) by omega] at hu
    refine le_trans (b:=((S.card:ℝ)*counts S (s ×ˢ s) (twice f))^m) ?_ ?_
    · rw [pow_succ',pow_mul]
      exact pow_le_pow_left₀ (sq_nonneg _) (counts_double hf.1 S) m
    rw [mul_pow]
    refine (mul_le_mul_of_nonneg_left hu (by positivity)).trans ?_
    rw [← mul_assoc,← pow_add,show m+(2^n+1) = 2^(n+1)+1 by unfold m;rw [pow_succ];omega]
    have h := pow_le_pow_left₀
      (sum_nonneg (s:=s ×ˢ s) fun p _ => trees_nn (d+(n+1)) (twice f p))
      (tree_square _ hf.1) m
    rw [← pow_mul,show 2*m = 2^(n+1) from (pow_succ' 2 n).symm] at h
    exact mul_le_mul_of_nonneg_left h (by positivity)

end Trio
end Runner
