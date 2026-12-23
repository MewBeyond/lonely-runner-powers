import Orbit.Emptiness

noncomputable section
open Finset
namespace Runner
namespace Trio
open Hue
namespace World
variable {A : World} {i j : ℕ}

lemma view_lag (A : World) (s : ℝ) (b : Bool) (i : ℕ) (x : ℝ) :
    A.view s b i x = pulseAt i (A.c i) A.width (x+lag s b) := by
  simp only [view,pulseAt,phase,show i*x-(A.c i-i*lag s b)=i*(x+lag s b)-A.c i by ring]

lemma raw_variation (hi : i ∈ A.S) (a : Hue) (s u : ℝ) :
    mean (A.marked s i a)-mean (A.marked u i a) ≤
    (4*(∑ j ∈ A.near i, (j:ℝ)))*|s-u| := by
  let E := fun j => endLayer j (A.c j) A.width |s-u|
  have he (j) (h : j ∈ A.near i) : Layer j |s-u| (E j) :=
    end_layer (A.speeds _ (near_iff.mp h).1) _ _ (abs_nonneg _)
  have h1 := Layer.sum (A:=fun j : ℕ => (j:ℝ)) he
  refine (((read (marked_ok hi s a)).sub (read (marked_ok hi u a))).le
    ((read h1.ok).translate h1.per s) ?_).trans h1.avg
  intro t
  by_cases g : A.marked s i a t = A.marked u i a t
  · rw [g,sub_self];exact h1.nn _
  have h2 : ∃ j ∈ A.near i, A.view s true j t ≠ A.view u true j t := by
    by_contra! h
    apply g
    refine mark_congr hi (fun j hj b => hit_congr ?_) _
    cases b
    · rfl
    exact h _ hj
  obtain ⟨j,hj,h⟩ := h2
  rw [view_lag,view_lag] at h
  have h3 : 1 ≤ E j (t+s) := pulse_changes j (A.c j) A.width |s-u|
    (t+s) (t+u) (by rw [add_sub_add_left_eq_sub]) h
  exact (sub_le_self _ (bit_nn _)).trans ((bit_le _).trans
    (h3.trans (single_le_sum (f:=fun j => E j (t+s)) (fun j ht => (he j ht).nn _) hj)))

lemma marked_cont (hi : i ∈ A.S) (a : Hue) : Continuous (fun s => mean (A.marked s i a)) := by
  let C := 4*(∑ j ∈ A.near i, (j:ℝ))
  have hc : 0 ≤ C := by unfold C;positivity
  refine (LipschitzWith.of_dist_le_mul (K:=⟨C,hc⟩) ?_).continuous
  intro s u
  rw [Real.dist_eq,Real.dist_eq,abs_le]
  have h := raw_variation hi a u s
  rw [abs_sub_comm] at h
  exact ⟨neg_le.mpr (by rw [neg_sub];exact h),raw_variation hi a s u⟩

lemma raw_cont (A : World) (a : Hue) : Continuous (fun s => A.raw s a) :=
  continuous_finset_sum _ (fun _ h => marked_cont h a)

lemma singles_cont (A : World) : Continuous A.singles :=
  ((A.raw_cont one).add (A.raw_cont two)).div_const _

lemma singles_zero (A : World) : A.singles 0 = 0 := by
  have h (i x) : A.witnessAt 0 i x true ↔ A.witnessAt 0 i x false := by
    simp only [witnessAt,hit,phase,lag,if_true,Bool.false_eq_true,if_false]
  have a (i) : A.marked 0 i one = fun _ => 0 := by
    funext x
    simp [marked,tag,h,bit_off (show ¬False from id)]
  have b (i) : A.marked 0 i two = fun _ => 0 := by
    funext x
    simp [marked,tag,h,bit_off (show ¬False from id)]
  simp [singles,raw,a,b,mean,avg_const zero_le_one]

lemma balanced (A : World) (h : ∃ s, aim ≤ A.singles s) : ∃ s, A.singles s = aim := by
  obtain ⟨s,h⟩ := h
  exact intermediate_value_univ 0 s A.singles_cont ⟨by rw [singles_zero];norm_num [aim],h⟩

end World
end Trio
end Runner
