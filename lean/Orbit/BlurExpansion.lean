import Orbit.BandWeights
import Orbit.FejerTail

noncomputable section
open Finset
namespace Runner
namespace Trio
open MeasureTheory

variable {N : ℕ} {G : Signal}

lemma scaled_ortho (c : ℂ) (n : ℤ) :
    cmean (fun t => c * spin n t) = if n=0 then c else 0 := by
  rw [cmean_scale,orthogonal]
  split <;> simp

lemma kernel_mean (hN : 0 < N) : mean (kernel N) = 1 := by
  apply Complex.ofReal_injective
  rw [mean_cast,Complex.ofReal_one]
  simp_rw [kernel_expansion]
  let u := fun n t => (weight N n:ℂ)*spin n t
  rw [cmean_sum (f:=u) (fun n _ => (spin_int n).const_mul _)]
  simp only [u,scaled_ortho,sum_ite_eq',if_pos (zero_mem_band _),weight_zero hN,
    Complex.ofReal_one]

def mode (G : Signal) (n : ℤ) : ℂ := cmean (fun t => spin (-n) t * (G t:ℂ))

lemma mode_bound (hG : Tame G) (hn : ∀ t, 0 ≤ G t) (n : ℤ) :
    ‖mode G n‖ ≤ mean G := by
  refine norm_integral_le_of_norm_le (hG.band 0 1) (Filter.Eventually.of_forall fun t => ?_)
  rw [norm_mul,spin_norm,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hn _)]

lemma mode_int (hG : Tame G) (n : ℤ) : CInt (fun t => spin (-n) t * (G t:ℂ)) := by
  have h : Integrable G (volume.restrict (Set.Ioo (0:ℝ) 1)) := hG.band ..
  exact h.ofReal.bdd_mul (spin_cont _).aestronglyMeasurable ⟨1,fun _ => (spin_norm ..).le⟩

def harmonicSum (N i : ℕ) (a : ℤ → ℂ) (t : ℝ) :=
  ∑ n ∈ band N, a n * spin (n*i) t

lemma blur_expansion (hG : Tame G) (N : ℕ) (x : ℝ) :
    (blur N G x:ℂ) = ∑ n ∈ band N, (weight N n:ℂ)*mode G n*spin n x := by
  let f := fun n t => ((weight N n:ℂ)*spin n x) * (spin (-n) t*(G t:ℂ))
  have he : (fun t => ((kernel N (x-t)*G t:ℝ):ℂ)) =
      fun t => ∑ n ∈ band N, f n t := by
    funext t
    rw [Complex.ofReal_mul,kernel_expansion,sum_mul]
    exact sum_congr rfl fun n _ => by rw [spin_sub]; unfold f; ring
  rw [blur,mean_cast,he,cmean_sum (f:=f) (fun n _ => (mode_int hG n).const_mul _)]
  refine sum_congr rfl fun n _ => ?_
  unfold f mode
  rw [cmean_scale]
  ring

lemma envelope_expansion (hG : Tame G) (N i : ℕ) (r t : ℝ) :
    (↑(blur N G (i*t)/r):ℂ) =
      harmonicSum N i (fun n => weight N n * mode G n / (r:ℂ)) t := by
  rw [Complex.ofReal_div,blur_expansion hG,sum_div]
  exact sum_congr rfl fun n _ => by rw [spin_at];ring

end Trio
end Runner
