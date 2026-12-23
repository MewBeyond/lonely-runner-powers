import Orbit.ScanTable

noncomputable section
open Finset
namespace Runner
variable {D : ℕ} {S : Finset ℕ} {f : Panel} {I : Schedule}
    {k M T Z e η z : ℝ} {q : Column}

lemma six_sum_le {F G : Mark → ℝ} {E : ℝ} (h : ∀ i, F i ≤ G i + E) :
    ∑ i ∈ six, F i ≤ ∑ i ∈ six, G i + 6*E := by
  apply (sum_le_sum (s:=six) fun i _ => h i).trans
  rw [sum_add_distrib,sum_six (fun _ => E)]
  exact le_of_eq (by ring)

lemma contractQ.scale (q : Column) (z m : ℝ) :
    contractQ q (fun i j => m*profileVec z i/50*(m*profileVec z j/50)) =
      q.quad (profileVec z)*(m^2/2500) := by
  unfold contractQ Column.quad
  rw [sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_mul]
  exact sum_congr rfl fun j _ => by ring

lemma contractQ.error {F G : Mark → Mark → ℝ} {E : ℝ} (h : ∀ i j, |F i j-G i j| ≤ E)
    (hc : q.Certified z) :
    contractQ q F ≤ contractQ q G + 36*(250000*E) := by
  have hs (i : Mark) :=
    six_sum_le (F:=fun j => q.Q i j * F i j) (G:=fun j => q.Q i j * G i j)
      (E:=250000*E) fun j => by
        rw [← sub_le_iff_le_add',← mul_sub]
        apply (le_abs_self _).trans
        rw [abs_mul]
        exact mul_le_mul (hc.entries i j) (h i j) (abs_nonneg _) (by norm_num)
  unfold contractQ
  rw [show 36*(250000*E)=6*(6*(250000*E)) by ring]
  exact six_sum_le hs

def tinyStep : ℝ := 1/10^14
lemma tinyStep_pos : 0 < tinyStep := by norm_num [tinyStep]
lemma tinyStep_le : tinyStep ≤ 1 := by norm_num [tinyStep]

lemma layout_bound_at (U : Setup D S k M tinyStep T Z e)
    (L : Layout D S k M f I) (hE : errorSum D M tinyStep Z e ≤ tinyStep)
    (hm : totalMass S f I ≤ 3/5)
    (hp : ∀ i, targetMass S f I T i = totalMass S f I*profileVec z i/50)
    (hc : q.Certified z) :
    area (occupied S f I) ≤ maxArea := by
  have h1 : totalMass S f I ≤ 1 := by linarith
  have h2 : ∀ i, targetMass S f I T i ≤ scan tinyStep T (tally S f I i) + 2*tinyStep := by
    intro i
    unfold tally
    linarith only [(abs_le.mp (moving_mean U L i)).1,
      mul_le_mul_of_nonneg_left h1 tinyStep_pos.le]
  have h3 := six_sum_le h2
  simp_rw [hp] at h3
  rw [← sum_div,← mul_sum,profile_total] at h3
  have h4 (i j) : |scan tinyStep T (corr S f I i j) -
      totalMass S f I*profileVec z i/50*(totalMass S f I*profileVec z j/50)| ≤ 5*tinyStep := by
    rw [← hp,← hp]
    exact (moving_moment U L h1 i j).trans (by linarith)
  have h5 := contractQ.error (F:=fun i j => scan tinyStep T (corr S f I i j))
    (G:=fun i j => totalMass S f I*profileVec z i/50*(totalMass S f I*profileVec z j/50))
    h4 hc
  rw [contractQ.scale] at h5
  have h6 := hc.average U.aux L (U.short L)
  apply hc.estimate (L.mass_nn I) hm
  linarith only [h3,h5,h6,show tinyStep=1/10^14 from rfl]

theorem layout_bound (hd : 0 < D) (hs : PosSet S) (hn : (S.card:ℝ) ≤ k)
    (hk : 32*M ≤ k) (hM : 1 ≤ M) (hz : 1 ≤ Z) (hr : Few k Z e S)
    (L : Layout D S k M f I) (hE : errorSum D M tinyStep Z e ≤ tinyStep)
    (hm : totalMass S f I ≤ 3/5) :
    area (occupied S f I) ≤ maxArea := by
  obtain ⟨T,ht,hu,hp⟩ := L.calibrate hs (zero_lt_one.trans_le hM) hk
  obtain ⟨z,h0,h1,hg⟩ := L.triple_range hp
  obtain ⟨q,hq⟩ := certificates h0 h1
  exact layout_bound_at
    ⟨hd,hs,hn,hk,hM,⟨ht,hu,tinyStep_pos,tinyStep_le⟩,hz,hr⟩ L hE hm (profile_formula hp hg) hq

end Runner
