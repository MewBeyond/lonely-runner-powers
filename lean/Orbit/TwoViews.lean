import Orbit.LocalPair

noncomputable section
open Finset
namespace Runner
namespace Trio
open Hue

def lag (s : ℝ) (b : Bool) : ℝ := if b then s else 0

namespace World
variable (A : World)

def width := level/(2*A.k)
def phase (s : ℝ) (b : Bool) (i : ℕ) := A.c i - i*lag s b
def hit (s : ℝ) (b : Bool) (i : ℕ) (x : ℝ) :=
  wrap (i*x-A.phase s b i) ≤ A.width
def awake (s : ℝ) (i : ℕ) (x : ℝ) := A.hit s false i x ∨ A.hit s true i x
def lit (s : ℝ) (i : ℕ) : Signal := fun x => bit (A.awake s i x)
def view (s : ℝ) (b : Bool) (i : ℕ) : Signal := pulseAt i (A.phase s b i) A.width
def near (i : ℕ) := room A.S i A.B
def between (i : ℕ) :=
  A.S.filter (fun j => j < i ∧ (A.B:ℝ) < high i j ∧ (high i j:ℝ) ≤ A.R)
def distant (i : ℕ) := remote A.S i A.k
def apart (i j : ℕ) := A.R < high i j
def elect (s : ℝ) (i : ℕ) (x : ℝ) :=
  A.awake s i x ∧ ∀ j ∈ A.near i, j < i → ¬A.awake s j x
def witnessAt (s : ℝ) (i : ℕ) (x : ℝ) (b : Bool) := ∃ j ∈ A.near i, A.hit s b j x
def tag (s : ℝ) (i : ℕ) (x : ℝ) (a : Hue) : Prop :=
  match a with
  | one => A.witnessAt s i x false ∧ ¬ A.witnessAt s i x true
  | two => ¬ A.witnessAt s i x false ∧ A.witnessAt s i x true
  | both => A.witnessAt s i x false ∧ A.witnessAt s i x true
def marked (s : ℝ) (i : ℕ) (a : Hue) : Signal :=
  fun x => bit (A.elect s i x ∧ A.tag s i x a)
def keep (s : ℝ) (i : ℕ) (x : ℝ) :=
  A.elect s i x ∧ ∀ j ∈ A.S, j < i → A.elect s j x → A.apart i j
def kept (s : ℝ) (i : ℕ) (a : Hue) : Signal :=
  fun x => bit (A.keep s i x ∧ A.tag s i x a)

variable {A} {i j l : ℕ} {s x : ℝ} {b : Bool}

lemma wpos (A : World) : 0 < A.width := div_pos level_pos (mul_pos (by norm_num) A.kpos)

lemma hit_eq (A : World) (s : ℝ) (b : Bool) (i : ℕ) (x : ℝ) :
    A.hit s b i x ↔ distV A.k A.c i (x+lag s b) ≤ level := by
  unfold hit phase width distV
  rw [le_div_iff₀ (mul_pos (by norm_num) A.kpos),mul_comm]
  rw [show i*x-(A.c i-i*lag s b) = i*(x+lag s b)-A.c i by ring]

lemma view_eq (A : World) (s : ℝ) (b : Bool) (i : ℕ) (x : ℝ) :
    A.view s b i x = bit (A.hit s b i x) := rfl

lemma near_iff : j ∈ A.near i ↔ j ∈ A.S ∧ high i j ≤ A.B := by
  simp only [near,room,mem_filter,Nat.cast_le]

lemma self_near (hi : i ∈ A.S) : i ∈ A.near i :=
  near_iff.mpr ⟨hi,(high_same (A.speeds _ hi)).trans_le A.Bpos⟩

lemma apart_symm (A : World) (i j : ℕ) : A.apart i j ↔ A.apart j i := by
  rw [apart,apart,high_swap]

lemma separate (h : A.apart i j) (hi : i ∈ A.S) : i ≠ j := by
  intro e
  subst j
  rw [apart,high_same (A.speeds _ hi),Nat.cast_one] at h
  exact not_le.mpr h A.R1

lemma distant_iff : j ∈ A.distant i ↔ j ∈ A.S ∧ (A.k:ℝ) < high i j := mem_filter
lemma distant_apart (g : j ∈ A.distant i) : A.apart i j :=
  A.Rk'.trans (distant_iff.mp g).2

lemma between_iff : j ∈ A.between i ↔ j ∈ A.S ∧ j < i ∧
    (A.B:ℝ) < high i j ∧ (high i j:ℝ) ≤ A.R := mem_filter

end World
end Trio
end Runner
