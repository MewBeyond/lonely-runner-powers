import Orbit.Distinct

noncomputable section
open Finset
namespace Runner
open MeasureTheory

def overlap (I J : Tile) (x y s : ℝ) :=
  avg 0 1 (fun t => I.test (t-x)*J.test (t+s-y))

def intersectionLen (I J : Tile) (r s : ℝ) :=
  avg I.l I.r (fun x => J.bar (x+s-r))

variable {v w n m : ℕ} {k M s : ℝ} {I J : Tile}

lemma overlap_tame (I J : Tile) (x y : ℝ) : Tame (overlap I J x y) := by
  refine Tame.integrate (F:=fun s t => I.test (t-x)*J.test (t+s-y)) ?_ 0 1
  exact Tame.mul (I.tame.comp (u:=fun p : ℝ × ℝ => p.2-x) (by fun_prop))
    (J.tame.comp (u:=fun p : ℝ × ℝ => p.2+p.1-y) (by fun_prop))

lemma intersection_tame (I J : Tile) (r : ℝ) : Tame (intersectionLen I J r) :=
  Tame.integrate (F:=fun s x => J.bar (x+s-r))
    (J.bar_tame.comp (u:=fun p : ℝ × ℝ => p.2+p.1-r) (by fun_prop)) I.l I.r

lemma overlap_swap (I J : Tile) (x y s : ℝ) :
    overlap I J x y s = overlap J I y x (-s) := by
  have h : Function.Periodic (fun t => I.test (t-x)*J.test (t+s-y)) 1 :=
    (I.per.sub_const x).mul ((J.per.sub_const y).add_const s)
  unfold overlap
  rw [← turn_translate h (-s)]
  refine avg_congr fun t _ => ?_
  rw [show -s+t+s = t by ring,mul_comm,add_comm (-s)]

lemma overlap_restrict (h : I.len ≤ 1) (J : Tile) (x y s : ℝ) :
    overlap I J x y s = avg I.l I.r (fun u => J.test (x+u+s-y)) := by
  have hp : Function.Periodic (fun t => I.test (t-x)*J.test (t+s-y)) 1 :=
    (I.per.sub_const x).mul ((J.per.sub_const y).add_const s)
  have hf : Function.Periodic (fun u => J.test (x+u+s-y)) 1 := by
    intro t
    dsimp only
    rw [show x+(t+1)+s-y = x+t+s-y+1 by ring,J.per]
  unfold overlap
  rw [← turn_translate hp x,← I.localize h hf]
  exact avg_congr fun t _ => by simp only [add_sub_cancel_left]

lemma overlap_lift (hv : 0 < v) (hw : 0 < w) (hn : n ∈ range v) (hm : m ∈ range w)
    (hM : 0 < M) (hk : 32*M ≤ k) (hI : I.fits k M v) (hJ : J.fits k M w)
    (hs : |s| ≤ 1/8) :
    bit (site v n ≠ site w m) * overlap I J (site v n) (site w m) s =
      ∑ z ∈ labelSet (pitch v w), bit (aligned v w n m z) *
        intersectionLen I J (offset v w z) s := by
  rw [overlap_restrict (hI.short hv hM hk),← avg_scale]
  let F := fun z x => bit (aligned v w n m z)*J.bar (x+s-offset v w z)
  have hF (z : ℤ) (_ : z ∈ labelSet (pitch v w)) : Band I.l I.r (F z) :=
    ((J.bar_tame.comp (u:=fun x => x+s-offset v w z) (by fun_prop)).scale _).band ..
  refine Eq.trans (avg_congr (g:=fun x => ∑ z ∈ labelSet (pitch v w), F z x)
    (fun x h => lift_distinct hv hw hn hm hM hk hJ (hI.abs hv hM hk ⟨h.1.le,h.2.le⟩) hs)) ?_
  rw [avg_sum hF]
  exact sum_congr rfl fun _ _ => avg_scale ..
end Runner
