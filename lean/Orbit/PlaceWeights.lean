import Orbit.FullFibre

noncomputable section
open Finset
namespace Runner
namespace Twelve

/-- At v over p, w is the local degree divided by the global degree,
and g includes the finite height correction. -/
structure Places where
  sites : Finset ℕ
  w : ℕ → ℝ
  g : ℕ → ℝ
  positive : ∀ v ∈ sites, 0 < w v
  total : ∑ v ∈ sites, w v = 1

namespace Places
variable (f : Places)

def avg : ℝ := ∑ v ∈ f.sites, f.w v*f.g v
def target (t : ℝ) := ∑ v ∈ f.sites, f.w v*t
def loss (t : ℝ) := ∑ v ∈ f.sites, f.w v*(t-f.g v)

lemma cancel (t : ℝ) : f.target t - f.loss t = f.avg := by
  unfold target loss avg
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro v _
  ring

lemma best : ∃ v ∈ f.sites, f.g v ≤ f.avg := by
  have ne : f.sites.Nonempty := by
    by_contra h
    have e := f.total
    rw [not_nonempty_iff_eq_empty.mp h] at e
    simp at e
  by_contra! h
  have k := sum_lt_sum_of_nonempty ne fun v hv =>
    mul_lt_mul_of_pos_left (h v hv) (f.positive v hv)
  rw [← sum_mul,f.total,one_mul] at k
  exact lt_irrefl f.avg k

end Places

/-- X column in O, equations for rates and increments, Lemmas
5.3 (large primes), 6.2 (two) and 6.5 (three, rational clause). -/
def highRate (p a m : ℕ) (g : ℝ) :=
  if p=2 then G*a-g ≤
    (if 3 ≤ a then 3*G-1/6 else if m=3 then 7/24 else 1/6)
  else if p=3 then G*a-g ≤ 5/36
  else if m=0 then 0 ≤ g
  else if a=0 then -max 0 ((4:ℝ)-m)/8 ≤ g
  else let k : ℝ := if m=3 then 3 else 4
       k*(if m=3 then 10009/100000 else G) + ((m:ℝ)-k)*(1162675/10000000) ≤ g

lemma highRate.transfer {p a m : ℕ} {x y : ℝ}
    (h : highRate p a m x) (e : x ≤ y) : Rates p a m y := by
  by_cases hp : p=2
  · subst p
    simp only [highRate,Rates,↓reduceIte,G] at *
    split at h
    · linarith
    · split at h <;> linarith
  simp only [highRate,Rates,hp,↓reduceIte] at h ⊢
  split
  next h₃ => simp only [h₃,↓reduceIte] at h;linarith
  rename_i h₃
  simp only [h₃,↓reduceIte] at h
  split
  next h₀ => simp only [h₀,↓reduceIte] at h;linarith
  rename_i h₀
  simp only [h₀,↓reduceIte] at h
  split
  next ha => simp only [ha,↓reduceIte] at h;exact h.trans e
  rename_i ha
  simp only [ha,↓reduceIte] at h
  split
  next hm => subst m;norm_num at h;linarith
  next hm => simp only [hm,↓reduceIte] at h;exact h.trans e

end Twelve
end Runner
