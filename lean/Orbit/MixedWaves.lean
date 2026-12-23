import Orbit.ProjectionSum

noncomputable section
open Finset
namespace Runner
variable {v w D N d a b Z : ℕ} {X Y W : ℝ}

lemma wave_cost (hd : 0 < d) (hc : a.Coprime b)
    (hw : 0 < W) (hZ : (Z:ℝ) ≤ W) (D : ℕ) (hx : 0 ≤ X) (hy : 0 ≤ Y) :
    (X*Y) * sectorCost D Z d ≤ divBudget * D * W^(1-alpha) *
    ((X * attenuation d b)^2 + (Y * attenuation d a)^2) := by
  have hu := divBudget_pos
  have hp : 0 ≤ attenuation d b := by unfold attenuation; positivity
  have hq : 0 ≤ attenuation d a := by unfold attenuation; positivity
  apply le_trans (mul_le_mul_of_nonneg_left
    ((sectorCost_le hd hw hZ D).trans (mul_le_mul_of_nonneg_left
      (attenuate hc hd) (by positivity))) (mul_nonneg hx hy))
  have e : (X*attenuation d b)*(Y*attenuation d a) ≤
      (X * attenuation d b)^2 + (Y * attenuation d a)^2 := by
    nlinarith [sq_nonneg (X*attenuation d b-Y*attenuation d a)]
  linarith only [mul_le_mul_of_nonneg_left e (by positivity :
    0 ≤ divBudget * D * W^(1-alpha))]

open scoped ComplexConjugate

lemma cross_stable {f g : ℕ → ℂ} (hf : Stable D v f) (hg : Stable D w g)
    (h1 : v ∣ N) (h2 : w ∣ N) :
    Stable D N (fun n => f n * conj (g n)) where
  congr i j e := by rw [hf.congr i j (e.of_dvd h1),hg.congr i j (e.of_dvd h2)]
  perm t h i := by
    rw [hf.perm t (h.of_dvd_left h1),hg.perm t (h.of_dvd_left h2)]

def scaleDiff (D : ℕ) (W : ℝ) (a b : ℕ) :=
  divBudget * D * W^(1-alpha) * (delay b + delay a)

lemma mixed_waves {f g : ℕ → ℂ}
    (hD : 0 < D) (hv : 0 < v) (hw : 0 < w) (ha : 0 < a) (hb : 0 < b)
    (h1 : v*b=N) (h2 : w*a=N) (hc : a.Coprime b)
    (hf : Stable D v f) (hg : Stable D w g)
    (hf2 : ∑ i ∈ range v, ‖f i‖^2 ≤ 1) (hg2 : ∑ i ∈ range w, ‖g i‖^2 ≤ 1)
    (hu : 0 < W) (hZ : (Z:ℝ) ≤ W) :
    ‖∑ i ∈ (range N).erase 0, f i * conj (g i) * waves N i Z‖ ≤ scaleDiff D W a b := by
  have hn : 0 < N := h1 ▸ mul_pos hv hb
  have hs := cross_stable hf hg (show v ∣ N from ⟨b,h1.symm⟩) (show w ∣ N from ⟨a,h2.symm⟩)
  apply le_trans (stable_bound hn hs hD Z)
  let A := divBudget * D * W^(1-alpha)
  let F := fun i => (‖f i‖ * attenuation (red N i) b)^2
  let G := fun i => (‖g i‖ * attenuation (red N i) a)^2
  refine le_trans (b:=∑ i ∈ range N, A*(F i+G i)) ?_ ?_
  · refine sum_le_sum fun i _ => ?_
    rw [norm_mul,RCLike.norm_conj]
    exact wave_cost (red_pos hn _) hc hu hZ _ (norm_nonneg _) (norm_nonneg _)
  rw [← mul_sum,sum_add_distrib]
  have := divBudget_pos
  exact mul_le_mul_of_nonneg_left (add_le_add (lift_energy hv hb h1 hf.congr hf2)
    (lift_energy hw ha h2 hg.congr hg2)) (by unfold A; positivity)

end Runner
