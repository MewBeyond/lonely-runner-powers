import Orbit.FourthRoots

noncomputable section
open Finset
namespace Runner
namespace Twelve
open Stem
variable {p a m : ℕ} {A : Cover p} {t : A.K}

def G : ℝ := 10729/100000
def chartLoss (p : ℕ) (ℓ : ℝ) : ℝ :=
  if p = 2 then min 0 (1/3-ℓ/2)
  else if p = 3 then -5*ℓ/18 + min 0 ((1-2*ℓ)/9)
  else -ℓ/2

def ceiling (A : Cover p) (a m : ℕ) (t : A.K) :=
  stemLoss p a m + depth A t + 3*three p/2

/-- Zero weight in the coordinate chart, O Lemma 5.2. -/
def Allows (M : Mark A t) (g : ℝ) :=
  ∀ ℓ : ℝ, 0 ≤ ℓ → M.ChartOK ℓ → chartLoss p ℓ ≤ g

lemma chart_ready (M : Mark A t) (h : Low a m) (ht : Stem A a m t) :
    M.ChartOK (ceiling A a m t) := by
  let b := stemLoss p a m + depth A t
  have hp := ht.nonneg
  have hv := (h.bounds p).1
  have hn : 0 ≤ stemLoss p a m := by linarith only [two_nn p,hv]
  have hb : two p ≤ b := by unfold b depth;linarith only [hp.1,hp.2,hv,two_nn p]
  have hb' := (two_nn p).trans hb
  have hi : A.AtLeast 0 1 := Or.inr A.one.ge
  have hs : A.Smooth (stemLoss p a m) 1 := A.exact_one.smooth (by rw [A.one];linarith)
  have hx : A.LogOK b (1+t) := ((hs.sum ht.regular hn hi ht.integral).logOK
    ht.plus_ne).raise (by unfold b depth;linarith only [hp.2])
  have hy : A.LogOK b (1-t) := ((hs.diff ht.regular hn hi ht.integral).logOK
    ht.minus_ne).raise (by unfold b depth;linarith only [hp.1])
  have hq := (A.i_reg.raise hb).prod hx hb' A.i_nz ht.plus_ne
  have he : A.LogOK b (M.u^3*(1-t)) := by
    rcases M.rule with he|he
    · rwa [he]
    rw [he]
    exact hq.neg hb' (mul_ne_zero A.i_nz ht.plus_ne)
  have hr := (he.factor hy hb' (pow_ne_zero 3 M.unz) ht.minus_ne).root hb' (by decide) M.unz
  have h₃ : A.v (↑(3:ℕ):A.K) = three p := by norm_num [A.at_three]
  rw [h₃] at hr
  rw [show ceiling A a m t = b+three p+three p/2 by unfold ceiling b;ring]
  exact M.chart hr (le_add_of_nonneg_left hb')

lemma off_gain {g : ℝ} {M : Mark A t} (h : Low a m) (ht : Stem A a m t)
    (hg : Allows M g) :
    -ceiling A a m t/2 + two p/3 + three p/9 ≤ g := by
  obtain ⟨h₁,h₂⟩ := ht.nonneg
  have hb : 2*two p + 3*three p/2 ≤ ceiling A a m t := by
    unfold ceiling depth
    linarith only [h₁,h₂,(h.bounds p).1]
  refine le_trans ?_ (hg _ (by linarith only [hb,two_nn p,three_nn p])
    (chart_ready M h ht))
  unfold chartLoss
  by_cases h₀ : p = 2
  · subst p
    norm_num [two,three,le_min_iff] at hb ⊢
    constructor <;> linarith
  by_cases h₃ : p = 3
  · subst p
    norm_num [two,three] at hb ⊢
    rw [min_eq_right (by linarith)]
    linarith
  simp [h₀,h₃,two,three]

end Twelve
end Runner
