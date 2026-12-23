import Orbit.TwoViews

noncomputable section
open Finset
namespace Runner

lemma bit_mono {P Q : Prop} (h : P → Q) : bit P ≤ bit Q := by
  by_cases u : P
  · rw [bit_on u,bit_on (h u)]
  rw [bit_off u];exact bit_nn _

lemma bit_inj {P Q : Prop} (h : bit P=bit Q) : P ↔ Q := by
  constructor
  · intro u
    by_contra v
    rw [bit_on u,bit_off v] at h
    exact one_ne_zero h
  intro u
  by_contra v
  rw [bit_off v,bit_on u] at h
  exact zero_ne_one h

lemma bit_or_le (P Q : Prop) : bit (P ∨ Q) ≤ bit P + bit Q := by
  by_cases g : P ∨ Q
  · rw [bit_on g]
    rcases g with a|a
    · rw [bit_on a];exact le_add_of_nonneg_right (bit_nn _)
    rw [bit_on a];exact le_add_of_nonneg_left (bit_nn _)
  rw [bit_off g];exact add_nonneg (bit_nn _) (bit_nn _)

lemma bit_sum_of_hit {α : Type*} {s : Finset α} {P : α → Prop} (h : ∃ a ∈ s, P a) :
    1 ≤ ∑ a ∈ s, bit (P a) := by
  obtain ⟨a,ha,g⟩ := h
  exact (bit_on g).ge.trans
    (single_le_sum (f:=fun a => bit (P a)) (fun _ _ => bit_nn _) ha)

lemma bit_biUnion {α : Type*} {s : Finset α} {P : α → Prop} {Q : Prop}
    (h : Q → ∃ a ∈ s, P a) :
    bit Q ≤ ∑ a ∈ s, bit (P a) := by
  by_cases g : Q
  · exact (bit_on g).trans_le (bit_sum_of_hit (h g))
  exact (bit_off g).trans_le (sum_nonneg fun _ _ => bit_nn _)

namespace Trio
open Hue
namespace World

variable {A : World} {s x : ℝ} {i j : ℕ}

lemma view_ok (A : World) (s : ℝ) (b : Bool) (i : ℕ) : Tame (A.view s b i) :=
  pulse_ok ..

lemma view_per (A : World) (s : ℝ) (b : Bool) (i : ℕ) :
    Function.Periodic (A.view s b i) 1 := pulse_per _ _ _

lemma view_mass (hi : i ∈ A.S) (s : ℝ) (b : Bool) :
    mean (A.view s b i) ≤ level / A.k :=
  (pulse_upper (A.speeds _ hi) _ A.wpos.le).trans_eq (by rw [width];ring)

lemma lit_le (A : World) (s : ℝ) (i : ℕ) (x : ℝ) :
    A.lit s i x ≤ A.view s false i x + A.view s true i x := bit_or_le ..

lemma mark_mass_le (A : World) (s : ℝ) (i : ℕ) (a : Hue) (x : ℝ) :
    A.marked s i a x ≤ A.lit s i x := bit_mono fun g => g.1.1

lemma kept_le (A : World) (s : ℝ) (i : ℕ) (a : Hue) (x : ℝ) :
    A.kept s i a x ≤ A.marked s i a x := bit_mono fun g => ⟨g.1.1,g.2⟩

lemma marked_total (A : World) (s : ℝ) (i : ℕ) (x : ℝ) :
    ∑ a ∈ palette, A.marked s i a x ≤ A.lit s i x := by
  rw [sum_palette]
  by_cases p : A.witnessAt s i x false <;> by_cases q : A.witnessAt s i x true <;>
    simp [marked,tag,p,q,bit_off (show ¬False from id)]
  all_goals first
    | exact bit_nn _
    | exact bit_mono fun g => g.1

end World
end Trio
end Runner
