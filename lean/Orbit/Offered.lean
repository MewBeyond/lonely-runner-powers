import Orbit.RepairRow

noncomputable section
open Finset
namespace Runner
namespace Sectors
open Rational Directions

def Feasible (h i j v w Z : ℕ) :=
  ∃ (r : Line) (F : ℕ), 0 < F ∧ prim r ∧ center v w r=Z ∧
    Admits h (2^i) (2^j) (base v w) (mult F r)

def reducedPrice (h i j : ℕ) : ℝ := 1+2*j-i-discount h j

def Offer (h i j v w z Z : ℕ) :=
  0 < Z ∧ Feasible h i j v w Z ∧ red z Z * red Z z ≤ 2^(3*j+1) ∧
    Funded h (reducedPrice h i j) (red z Z) (red Z z)

variable {h i j v w z : ℕ} {S : Finset ℕ}

theorem big_offer (hh : Active h) (H : ValGap h S) (hs : PosSet S)
    (hv : v ∈ S) (hw : w ∈ S) (hz : z ∈ S) (W : Witness h j v w z)
    (hb : 2*(2^j)^2 < red z (v.gcd w)) :
    ∃ i ∈ range (j+1), ∃ Z, Offer h i j v w z Z := by
  obtain ⟨C,Q,hc,hq,ec,eq,ep⟩ := W.parts (hs _ hv) (hs _ hz)
  have ht := thick_numerator H hs hv hw hz
  rw [eq] at ht hb
  obtain ⟨E,F,n,he,hr,hf,hn,en⟩ := repair_factors hh W.dpos hq ht
  have hef := Nat.le_of_dvd W.dpos hf
  have hE : E ≤ 2^j := (Nat.le_mul_of_pos_right _ hr.1).trans (hef.trans W.scale_cap)
  have hF : F ≤ W.d := (Nat.le_mul_of_pos_left _ he).trans hef
  have hC : C ≤ 2^j := by
    have hh := W.right
    rw [ec] at hh
    exact (Nat.le_mul_of_pos_left _ (red_pos (Nat.gcd_pos_of_pos_left _ (hs _ hv)) _)).trans hh
  have h₁ := repair_large hr.1 hef en W.left hb
  obtain ⟨i,hi,h₂,h₃⟩ := dyadic_size (mul_pos hr.1 W.nonzero)
    ((Nat.mul_le_mul_right _ hF).trans W.left)
  refine ⟨i,hi,center v w W.r,W.center_pos (hs _ hz),
    ⟨W.r,F,hr.1,W.reduced,rfl,repaired_row he hc hE hC hn en ep h₂ (dyadic_large h₃ h₁)⟩,?_⟩
  rw [(W.ratio (hs _ hz)).1,(W.ratio (hs _ hz)).2]
  refine ⟨short_product ?_ W.right,repair_fund hr W.left W.right h₃ W.credit⟩
  exact W.scale_cap.trans ((le_self_pow₀ (by exact Nat.one_le_pow _ _ (by decide)) (by decide)).trans
    (Nat.le_mul_of_pos_left _ (by decide)))

end Sectors
end Runner
