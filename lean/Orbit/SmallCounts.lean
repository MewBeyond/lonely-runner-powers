import Orbit.Quadratic

noncomputable section
open Finset
namespace Runner
open Mark
namespace Column
variable (q : Column)

/-- Restrict the six nested loops to the remaining budget. -/
def accepts (a b c d e f : ℤ) : Bool :=
  decide (20000*(a+b+c+d+e+f-1)+q.diag a b c d e f ≤
    q.p*(max (a+d+f-1) 0+max (c+e+f-1) 0) +
     q.s*max (b+d+e+f-1) 0 + q.form a b c d e f)

def smallCheck : Bool :=
  (List.range 6).all fun a =>
  (List.range (6-a)).all fun b =>
  (List.range (6-a-b)).all fun c =>
  (List.range (6-a-b-c)).all fun d =>
  (List.range (6-a-b-c-d)).all fun e =>
  (List.range (6-a-b-c-d-e)).all fun f => q.accepts a b c d e f

lemma tuple (h : q.smallCheck = true) {a b c d e f : ℕ} (ht : a+b+c+d+e+f < 6) :
    q.accepts a b c d e f = true := by
  simp only [smallCheck,List.all_eq_true,List.mem_range] at h
  exact h a (by omega) b (by omega) c (by omega) d (by omega) e (by omega) f (by omega)

lemma small (h : q.smallCheck = true) (x : Mark → ℝ)
    (hx : IntegralCounts x) (ht : ∑ i ∈ six, x i < 6) :
    20000*((∑ i ∈ six, x i)-1)+q.lin x ≤
      q.p*(excess (seenL x)+excess (seenR x))+q.s*excess (seenM x)+q.quad x := by
  choose n hn using hx
  simp only [sum_six,hn] at ht
  have hm : n first + n solo + n last + n early + n late + n full < 6 := by
    exact_mod_cast (show (n first:ℝ) + n solo + n last + n early + n late + n full < 6 by
      linarith)
  have g := q.tuple h hm
  rw [accepts,decide_eq_true_eq] at g
  simp only [form,diag,Int.cast_id,← add_assoc] at g
  simp only [sum_six,← add_assoc,seenL,seenR,seenM,excess,form_eq,diag_eq,form,diag,hn]
  exact_mod_cast g

set_option maxHeartbeats 4000000 in
lemma small₁ : col₁.smallCheck = true := by decide +kernel

set_option maxHeartbeats 4000000 in
lemma small₂ : col₂.smallCheck = true := by decide +kernel

set_option maxHeartbeats 4000000 in
lemma small₃ : col₃.smallCheck = true := by decide +kernel

end Column
end Runner
