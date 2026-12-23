import Orbit.WittData

noncomputable section
open Finset
namespace Runner
namespace Rational.WittData
variable {p : ℕ} (D : WittData p)

lemma power {Z : D.K} (hz : Z ∈ D.brackets) (n : ℕ) :
    D.ν (D.θ (Z^n)) = n*D.ν (D.θ Z) := by
  induction n with
  | zero =>
    have h := D.log_mul 1 1 one_ne_zero one_ne_zero
    rw [one_mul] at h
    rw [pow_zero,map_one,Nat.cast_zero,zero_mul]
    linarith
  | succ n ih =>
    rw [pow_succ,map_mul,D.log_mul _ _ (D.nz _ (D.brackets.pow_mem hz n)) (D.nz _ hz),ih]
    push_cast
    ring

lemma bracket {Z : D.K} {x : ℝ} (hz : Z ∈ D.brackets) (hx : D.ν (D.θ Z) = x/2) :
    D.prism.Bracket p x Z := by
  refine ⟨D.unit hz,D.nz Z hz,hx,?_⟩
  intro n hn
  apply D.order _ (D.brackets.pow_mem hz 2) _ (D.brackets.pow_mem D.at_p n)
  rw [D.power hz,D.power D.at_p,hx,map_sub,D.kill,sub_zero,D.normalize]
  push_cast
  linarith

end Rational.WittData
end Runner
