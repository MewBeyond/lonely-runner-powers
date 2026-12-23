import Orbit.Project

noncomputable section
open Finset
namespace Runner

variable {s t S T P D : Finset ℕ} {p i j : ℕ} {thin : Bool} {E : Finset (ℕ × ℕ)}
    {x y : ℕ → ℝ} {M : ℝ}

def levels (s t : Finset ℕ) (p : ℕ) := (s.image (ord p)) ∪ (t.image (ord p))

namespace Win
variable (H : Win thin E S T P s t D x y M)
include H

lemma level_grid (p : ℕ) : Grid (levels s t p)
    (cell s t (ord p) (mass (pay thin E P D) x y M))
    (fiberMass s x (ord p)) (fiberMass t y (ord p)) :=
  H.toBalanced.grid (fun _ hi => mem_union_left _ (mem_image_of_mem _ hi))
    (fun _ hj => mem_union_right _ (mem_image_of_mem _ hj))

lemma layer (hP : Primes P) (hp : p ∈ P) (hd : p ∉ D) (a b : ℕ) :
    bonus thin p * cell s t (ord p) (mass (pay thin E P D) x y M) a b ≤
      face thin p a b * damp p ^ vgap a b *
        wt (fiberMass s x (ord p) a) * wt (fiberMass t y (ord p) b) := by
  let A := cut s (ord p) a
  let B := cut t (ord p) b
  have h0 : hurdle thin p a b *
      score A B (pay thin E P D) x y =
      face thin p a b * score A B (pay thin E P (insert p D)) x y := by
    unfold score
    rw [mul_sum,mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [mul_sum,mul_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [← mul_assoc,← mul_assoc,
      swap_pay E hp hd a b (mem_filter.mp hi).2 (mem_filter.mp hj).2]
    ring
  have h1 : score A B (pay thin E P (insert p D)) x y ≤
      M * (wt (∑ i ∈ A, x i) * wt (∑ j ∈ B, y j)) := by
    refine score_control ?_ (fun i _ => prob_nn H.xl i) (fun j _ => prob_nn H.yr j)
    exact fun u hu v hv => H.top _ _ _
      (H.more hp (prob_nonempty hu) (prob_nonempty hv)) u hu v hv
  have e : cell s t (ord p) (mass (pay thin E P D) x y M) a b =
      score A B (pay thin E P D) x y / M := by
    unfold cell box mass score A B
    simp only [← sum_div]
  rw [e,← mul_div_assoc,div_le_iff₀ H.pos]
  have r := h0.trans_le (mul_le_mul_of_nonneg_left h1 (face_range ..).1)
  unfold hurdle at r
  rw [div_mul_eq_mul_div,div_le_iff₀ (pow_pos (damp_pos (hP p hp)) _)] at r
  refine r.trans_eq ?_
  unfold fiberMass A B
  ring

lemma rule (hP : Primes P) (hp : p ∈ P) (hd : p ∉ D) :
    Fine (levels s t p) (cell s t (ord p) (mass (pay thin E P D) x y M))
      (fiberMass s x (ord p)) (fiberMass t y (ord p)) (tariff thin p) (damp p) ∧
      Budget (tariff thin p) (damp p) (waste p) := by
  have hg := H.level_grid p
  have h := H.layer hP hp hd
  constructor
  · intro i hi j hj he
    have hs := h i j
    rw [face,if_neg he] at hs
    exact (le_mul_of_one_le_left (hg.mn i hi j hj) (bonus_ge _ _)).trans hs
  cases thin
  · by_cases hsmall : p ∈ small
    · exfalso
      have he := hg.global (c:=price p) (damp_nn p) (damp_lt (hP p hp))
        (zero_le_one.trans (price_ge p)) (by
          intro i _ j _
          have hh := h i j
          simpa only [bonus, Bool.false_eq_true,if_false,face,tariff,ite_self,one_mul] using hh)
      rw [price,if_pos hsmall] at he
      exact (price_good hsmall).2.not_ge he
    exact budget_far (hP p hp) hsmall
  exact budget_all (hP p hp)

end Win
end Runner
