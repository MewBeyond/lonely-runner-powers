import Orbit.SmoothingBudget

noncomputable section
open Finset
namespace Runner
namespace Trio.World
variable {A : World} {i j l : ℕ} {s : ℝ}

abbrev System (A : World) := ∀ i : ℕ, Hue → Cover A.N i

def Dominates (A : World) (s : ℝ) (U : A.System) :=
  ∀ i ∈ A.S, ∀ a, (U i a).Bound (clock A.L (A.marked s i a)) (A.cap s i a)

lemma envelope (hB : 1024 ≤ A.B) (hi : i ∈ A.S) (s : ℝ) (a : Hue) :
    ∃ P : Cover A.N i, P.Bound (clock A.L (A.marked s i a)) (A.cap s i a) := by
  obtain ⟨F,hf,he⟩ := mark_clocked hi s a
  rw [he]
  apply Cover.exists_bound hf A.Np A.radius_pos A.radius_le retained_pos (retained_le hB)
  have hu := mark_scaled hi s a
  rw [he,mean_clock hf.ok hf.per (A.speeds _ hi)] at hu
  rw [hu]
  exact cap_allowance hi s a

lemma envelopes (hB : 1024 ≤ A.B) (s : ℝ) : ∃ U, A.Dominates s U := by
  choose! U hU using fun i (hi : i ∈ A.S) a => envelope hB hi s a
  exact ⟨U,hU⟩

lemma Dominates.kept {U : A.System} (h : A.Dominates s U) (hi : i ∈ A.S) (a : Hue) (t : ℝ) :
    A.kept s i a (A.L*t) ≤ (U i a).x t :=
  (kept_le ..).trans ((h i hi a).1 t)

lemma Dominates.coeff {U : A.System} (h : A.Dominates s U) (hi : i ∈ A.S)
    (a : Hue) {n : ℤ} (hn : n ∈ band A.N) : ‖(U i a).a n‖ ≤ 6/A.k :=
  ((h _ hi a).2 _ hn).trans (cap_bound hi s a)

lemma kept_per (A : World) (i : ℕ) (s : ℝ) (a : Hue) :
    Function.Periodic (A.kept s i a) 1 := by
  intro t
  have he (b j) : A.hit s b j (t+1) ↔ A.hit s b j t := bit_inj (A.view_per s b j t)
  cases a <;> simp only [kept,keep,tag,witnessAt,elect,awake,he]

lemma kept_clock₂ (hi : i ∈ A.S) (hj : j ∈ A.S) (s : ℝ) (a b : Hue) :
    correlate (clock A.L (A.kept s i a)) (clock A.L (A.kept s j b)) =
    correlate (A.kept s i a) (A.kept s j b) :=
  mean_clock ((kept_ok hi s a).mul (kept_ok hj s b))
    ((A.kept_per i s a).mul (A.kept_per j s b)) A.Lpos

lemma kept_clock₃ (hi : i ∈ A.S) (hj : j ∈ A.S) (hl : l ∈ A.S)
    (s : ℝ) (a b c : Hue) :
    triple (clock A.L (A.kept s i a)) (clock A.L (A.kept s j b)) (clock A.L (A.kept s l c)) =
    triple (A.kept s i a) (A.kept s j b) (A.kept s l c) :=
  mean_clock (((kept_ok hi s a).mul (kept_ok hj s b)).mul (kept_ok hl s c))
    (((A.kept_per i s a).mul (A.kept_per j s b)).mul (A.kept_per l s c)) A.Lpos

end Trio.World
end Runner
