import Orbit.Recover
import Orbit.Metric

noncomputable section
open Finset
namespace Runner

variable {D u v : ℕ} {S : Finset ℕ} {c : ℕ → ℝ} {k M Z e h μ y : ℝ}

lemma inner_anti (hk : 0 < k) (hh : 0 < h) (hy : 0 < y)
    (hu : 0 < u) (hv : u ≤ v) : inner k h v y ≤ inner k h u y := by
  rcases hv.eq_or_lt with rfl|h1
  · exact le_rfl
  have h2 : cap h u ≤ cap h v := by unfold cap;gcongr
  exact mul_le_mul (reach_anti hk hu h1 hy).le (sub_le_sub_left h2 _)
    (sub_nonneg.mpr (cap_le ..)) (reach_pos hk hu hy).le

lemma radius_for_deck (hd : 0 < D) (hk : 0 < k) (hh : 0 < h)
    (hμ : 0 < μ) (hM : D*μ ≤ M) (hv : 0 < v) :
    inner k h v (1/μ) ≤ M/(2*k*(D*v:ℕ)) := by
  refine (inner_lt hk hv (by positivity) hh).le.trans ?_
  have he : reach k v (1/μ) = D*μ/(2*k*(D*v:ℕ)) := by
    unfold reach rad
    push_cast
    field_simp
  rw [he]
  exact div_le_div_of_nonneg_right hM (by positivity)

lemma inner_mass (hk : 0 < k) (hs : PosSet S) (hμ : 0 < μ) (h : ℝ) :
    ∑ v ∈ S, v*(2*inner k h v (1/μ)) = μ*S.card/k - μ*flow k h S := by
  have h1 : μ*S.card/k = ∑ _v ∈ S, μ/k := by simp only [sum_const,nsmul_eq_mul];ring
  rw [h1,flow,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun v g => ?_
  have hv := hs _ g
  unfold inner reach rad pace
  field_simp

lemma core_layout (hc : Lattice D S c) (hs : PosSet S) (hd : 0 < D)
    (hn : (S.card:ℝ) ≤ k) (hk : 32*M ≤ k) (hM : 1 ≤ M)
    (hμ : 0 < μ) (hD : D*μ ≤ M) (hh : 0 < h)
    (hz : 1 ≤ Z) (hr : Few k Z e S) (hE : errorSum D M tinyStep Z e ≤ tinyStep)
    (hb : μ*S.card/k - μ*flow k h S ≤ 3/5) :
    area (cores k h S c (1/μ)) ≤ maxArea := by
  have hk' : 0 < k := by linarith
  have h1 := fun v hv => inner_nn hk' (hs v hv) (by positivity : 0 < 1/μ) h
  have h2 := fun v hv => radius_for_deck hd hk' hh hμ hD (hs v hv)
  have L := hc.layout hd hs h1 h2
  have hw := hc.deck_budget hd hs h1
  rw [inner_mass hk' hs hμ] at hw
  have hn' : ((carriers D S).card:ℝ) ≤ k := (Nat.cast_le.mpr card_image_le).trans hn
  exact (hc.area_recover hs hd (fun _ g _ _ e =>
    inner_anti hk' hh (by positivity : 0 < 1/μ) (hs _ g) e)).trans
    (layout_bound hd (carriers_pos hs hd) hn' hk hM hz
      (hr.carriers_scale hd) L hE (hw.trans hb))

lemma trivial_survival (hs : PosSet S) (hk : 0 < k) (hμ : 0 < μ) (c : ℕ → ℝ) :
    1 - μ*S.card/k ≤ survival k S c μ := by
  let r := fun v : ℕ => μ/(2*k*v)
  have h : Set.univ ⊆ good k S c μ ∪ blanket S c r := by
    intro x _
    by_cases hx : x ∈ good k S c μ
    · exact .inl hx
    rw [good_exact hk] at hx
    push Not at hx
    obtain ⟨v,hv,n,hn⟩ := hx
    rw [node_dist (hs _ hv)] at hn
    refine .inr ((blanket_mem hs).mpr ⟨v,hv,n,?_⟩)
    unfold r
    rw [← div_div,le_div_iff₀ (Nat.cast_pos.mpr (hs _ hv)),mul_comm]
    exact hn
  have h1 : area (blanket S c r) ≤ μ*S.card/k := by
    have hb (v : ℕ) (_ : v ∈ S) : 0 ≤ r v := by unfold r;positivity
    have e : μ*S.card/k = ∑ _v ∈ S, μ/k := by simp only [sum_const,nsmul_eq_mul];ring
    rw [e]
    refine (blanket_upper S c hb).trans (sum_le_sum fun v hv => ?_)
    have hv' := hs _ hv
    exact le_of_eq (by unfold r;field_simp)
  have ht := (area_mono h).trans (area_union ..)
  rw [area_all] at ht
  unfold survival
  linarith

end Runner
