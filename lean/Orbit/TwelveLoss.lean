import Orbit.PairedFibres

noncomputable section
open Finset
namespace Runner
namespace Twelve

/-- One worst pair out of six pairs of marks, at a fixed place.
Only the fourth powers are constrained to be rational inputs. -/
def Test (p a m : ℕ) (g : ℝ) :=
  ∃ (A : Cover p) (t : A.K) (_ : Stem A a m t) (M : Mark A t) (N : Mark A (A.i*t))
    (x y : ℝ), Allows M x ∧ Allows N y ∧ (x+y)/2 ≤ g

def defect (m : ℕ) := min m (4-m)
def extras (p : ℕ) := 2*two p/3+23*three p/36

variable {p a m : ℕ} {g : ℝ}

lemma low_cost (h : Low a m) :
    G*a + rationalLoss a/2 - (m-a:ℕ)/8 + a/4 ≤ 3/8*(defect m:ℝ) := by
  obtain ⟨h₁,h₂⟩ := h
  rcases h₂ with rfl|rfl <;> rcases h₁ with rfl|rfl <;>
    norm_num [G,rationalLoss,defect]

lemma low_loss (h : Low a m) (hg : Test p a m g) :
    G*a-g ≤ 3/8*(defect m:ℝ) + extras p := by
  obtain ⟨A,t,ht,M,N,x,y,hx,hy,e⟩ := hg
  have h₁ := off_gain h ht hx
  have h₂ := off_gain h ht.next hy
  unfold ceiling stemLoss at h₁ h₂
  unfold extras
  linarith only [h₁,h₂,e,ht.depth_sum,low_cost h]

/-- Published local rates outside orders one and two.
At the two small primes we only retain a common upper bound
on all three cases of O Lemma 6.2 and the rational part of 6.5. -/
def Rates (p a m : ℕ) (g : ℝ) :=
  if p=2 then G*a-g ≤ 7/24
  else if p=3 then G*a-g ≤ 5/36
  else if m=0 then 0 ≤ g
  else if a=0 then -max 0 ((4:ℝ)-m)/8 ≤ g
  else if m=3 then 3*(10009/100000:ℝ) ≤ g
  else 4*G+((m:ℝ)-4)*(1162675/10000000) ≤ g

lemma other_loss (ha : a=0 ∨ a=m) (h : m=0 ∨ 3 ≤ m) (hg : Rates p a m g) :
    G*a-g ≤ 3/8*(defect m:ℝ) + extras p := by
  have hn : 0 ≤ 3/8*(defect m:ℝ) := by positivity
  by_cases h₂ : p=2
  · subst p;norm_num [Rates,extras,two,three] at hg ⊢;linarith
  by_cases h₃ : p=3
  · subst p;norm_num [Rates,extras,two,three] at hg ⊢;linarith
  simp only [Rates,h₂,h₃,↓reduceIte] at hg
  simp [extras,two,three,h₂,h₃]
  rcases h with rfl|h
  · have : a=0 := by omega
    simpa [this,defect] using hg
  rcases h.eq_or_lt with h|h
  · subst m
    rcases ha with rfl|rfl <;> norm_num [G,defect] at hg ⊢ <;> linarith
  have hm : (4:ℝ) ≤ m := by exact_mod_cast h
  have h0 : m ≠ 0 := by omega
  have h3 : m ≠ 3 := by omega
  rcases ha with rfl|rfl
  · simp [h0,max_eq_left (show (4:ℝ)-m ≤ 0 by linarith)] at hg
    simp only [Nat.cast_zero,mul_zero];linarith
  simp [h0,h3,G] at hg
  unfold G
  linarith

end Twelve
end Runner
