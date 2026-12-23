import Orbit.MedianLoss

noncomputable section
open Finset
namespace Runner

def anchor (P D : Finset ℕ) (n : ℕ → ℕ) (i : ℕ) :=
  pack P (fun p => if p ∈ D then ord p i else n p)

variable {S T s t P D : Finset ℕ} {i j u v p : ℕ} {n : ℕ → ℕ} {E : Finset (ℕ × ℕ)}

lemma anchor_pos (hp : Primes P) (D : Finset ℕ) (n : ℕ → ℕ) (i : ℕ) :
    0 < anchor P D n i := pack_pos hp _

lemma anchor_here (hp : Primes P) (hd : D ⊆ P) (hs : Flat s D)
    (hi : i ∈ s) (hu : u ∈ s) (hn : p ∈ D) :
    ord p (anchor P D n i) = ord p u := by
  rw [anchor,ord_pack hp,if_pos (hd hn),if_pos hn,hs p hn i hi u hu]

lemma anchor_out (hp : Primes P) (hn : p ∉ D) :
    ord p (anchor P D n i) = if p ∈ P then n p else 0 := by
  rw [anchor,ord_pack hp,if_neg hn]

lemma clean_red (hp : Primes P) (H : State S T P s t D)
    (hi : i ∈ s) (hj : j ∈ t) (hu : u ∈ s) (hv : v ∈ t)
    (ux : 0 < u) (vx : 0 < v) (hc : Covers P s) (hc' : Covers P t)
    (he : ∀ p ∈ P \ D, ¬drift p (n p) u v) :
    red u v = red (anchor P D n i) (anchor P D n j) *
      (red u (anchor P D n i) * red (anchor P D n j) v) := by
  have i0 := anchor_pos hp D n i
  have j0 := anchor_pos hp D n j
  apply Nat.eq_of_factorization_eq (red_pos ux v).ne'
    (Nat.mul_pos (red_pos i0 _) (Nat.mul_pos (red_pos ux _) (red_pos j0 _))).ne'
  intro p
  change ord p _ = ord p _
  rw [ord_mul (red_pos i0 _) (Nat.mul_pos (red_pos ux _) (red_pos j0 _)),
    ord_mul (red_pos ux _) (red_pos j0 _),ord_red ux vx,ord_red i0 j0,
    ord_red ux i0,ord_red j0 vx]
  by_cases h : p ∈ D
  · rw [anchor_here hp H.sub H.fl hi hu h,anchor_here hp H.sub H.fr hj hv h]
    omega
  rw [anchor_out hp h,anchor_out hp h]
  by_cases g : p ∈ P
  · rw [if_pos g]
    have r := he p (mem_sdiff.mpr ⟨g,h⟩)
    unfold drift at r
    omega
  rw [if_neg g,hc u hu p g,hc' v hv p g]

lemma State.flip (H : State S T P s t D) : State T S P t s D :=
  ⟨H.right,H.left,H.right_ne,H.left_ne,H.sub,H.fr,H.fl⟩

lemma anchor_pack (hp : Primes P) (H : State S T P s t D)
    (hi : i ∈ s) (hj : j ∈ t) (hu : u ∈ s) (hv : v ∈ t) (n : ℕ → ℕ) :
    red (anchor P D n i) (anchor P D n j) * red (anchor P D n j) (anchor P D n i) =
      pack D (fun p => vgap (ord p u) (ord p v)) := by
  have i0 := anchor_pos hp D n i
  have j0 := anchor_pos hp D n j
  apply Nat.eq_of_factorization_eq (Nat.mul_pos (red_pos i0 _) (red_pos j0 _)).ne'
    (pack_pos (hp.sub H.sub) _).ne'
  intro p
  change ord p _ = ord p _
  rw [ord_pack (hp.sub H.sub),ord_mul (red_pos i0 _) (red_pos j0 _),
    ord_red i0 j0,ord_red j0 i0]
  by_cases h : p ∈ D
  · rw [anchor_here hp H.sub H.fl hi hu h,anchor_here hp H.sub H.fr hj hv h,if_pos h]
    rfl
  rw [if_neg h,anchor_out hp h,anchor_out hp h]
  simp

end Runner
