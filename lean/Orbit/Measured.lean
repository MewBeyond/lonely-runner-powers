import Orbit.Slots

noncomputable section
open Finset
namespace Runner
variable {S : Finset ℕ} {f g : Panel} {I J : Schedule} {k M η T : ℝ}

lemma totalMass_eq (S : Finset ℕ) (f : Panel) (I : Schedule) :
    totalMass S f I = ∑ i ∈ slots S, light f i * (I i.1).len := by
  rw [sum_slots,totalMass]
  exact sum_congr rfl fun v _ => by simp only [Tile.massAt,light,← sum_mul,mul_comm]

lemma flash_single (H : Step η T)
    (h : ∀ v ∈ S, (I v).len ≤ 1) (f : Panel) (b : ℝ) :
    scan η T (single S (flash f I b)) = totalMass S f I := by
  rw [totalMass_eq,single_scan (flash_readable S f I b)]
  refine sum_congr rfl fun i hi => H.mean_free fun s => ?_
  change avg 0 1 (fun t => light f i*(I i.1).test (t+b*s-center i)) = _
  rw [avg_scale]
  have he (t : ℝ) : t+b*s-center i = t-(center i-b*s) := by ring
  simp_rw [he,(I i.1).test_mean (h _ (mem_slots.mp hi).1)]

lemma joint_centered (I J : Tile) (x y a b s : ℝ) :
    avg 0 1 (fun t => I.test (t+a*s-x)*J.test (t+b*s-y)) =
      overlap I J x y ((b-a)*s) := by
  have h : Function.Periodic (fun t => I.test (t-x)*J.test (t+(b-a)*s-y)) 1 :=
    (I.per.sub_const x).mul ((J.per.sub_const y).add_const _)
  unfold overlap
  rw [← turn_translate h (a*s)]
  exact avg_congr fun t _ => by
    rw [add_comm t (a*s),show a*s+t+(b-a)*s=t+b*s by ring]

lemma flash_atom (f g : Panel) (I J : Schedule) (a b η T : ℝ) (i j : Slot) :
    scan η T (fun p => flash f I a i p * flash g J b j p) =
      light f i * light g j * slide η T (fun s =>
       overlap (I i.1) (J j.1) (center i) (center j) ((b-a)*s)) := by
  let h := fun p : Sample => (I i.1).test (p.2+a*p.1-center i)*(J j.1).test (p.2+b*p.1-center j)
  have he (p : Sample) : flash f I a i p * flash g J b j p =
      (light f i*light g j)*h p := by unfold flash h;ring
  simp_rw [he]
  rw [scan_scale,scan]
  unfold h
  simp_rw [joint_centered]

lemma slide_sum {ι : Type*} {A : Finset ι} {F : ι → ℝ → ℝ}
    (hf : ∀ i ∈ A, Tame (F i)) (η T : ℝ) :
    slide η T (fun s => ∑ i ∈ A, F i s) = ∑ i ∈ A, slide η T (F i) := by
  unfold slide
  rw [avg_sum (F:=F) (fun i h => (hf i h).band ..),sum_div]

lemma slide_scale (η T c : ℝ) (f : ℝ → ℝ) :
    slide η T (fun x => c * f x) = c * slide η T f := by
  rw [slide,avg_scale,mul_div_assoc];rfl

lemma joint_components (v w : ℕ) (f g : ℕ → ℝ) (I J : Tile) (d η T : ℝ) :
    slide η T (fun s => joint v w f g I J (d*s)) =
      ∑ n ∈ range v, ∑ m ∈ range w, bit (site v n ≠ site w m) *
        (f n*g m * slide η T (fun s => overlap I J (site v n) (site w m) (d*s))) := by
  let A := fun n m s => (f n*g m)*
    (bit (site v n ≠ site w m)*overlap I J (site v n) (site w m) (d*s))
  have h (n m : ℕ) (_ : m ∈ range w) : Tame (A n m) :=
    (((overlap_tame ..).comp (u:=fun s => d*s) (by fun_prop)).scale _).scale _
  have h' (n : ℕ) (_ : n ∈ range v) := Tame.sum (h n)
  refine (slide_sum h' η T).trans (sum_congr rfl fun n _ => ?_)
  rw [slide_sum (h n)]
  refine sum_congr rfl fun m _ => ?_
  unfold A
  rw [slide_scale,slide_scale,mul_left_comm]

end Runner
