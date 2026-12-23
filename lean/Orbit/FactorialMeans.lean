import Orbit.FallingCounts
import Orbit.MomentTest

noncomputable section
open Finset
namespace Runner
namespace Trio

def triple (f g h : Signal) : ℝ := mean (fun x => f x*g x*h x)

lemma read_pair {f g : Signal} (hf : Tame f) (hg : Tame g) :
    Reads (fun t => f t * g t) (correlate f g) := read (hf.mul hg)

lemma read_triple {f g h : Signal} (hf : Tame f) (hg : Tame g) (hh : Tame h) :
    Reads (fun t => f t * g t * h t) (triple f g h) := read ((hf.mul hg).mul hh)

namespace World

def y (A : World) (s : ℝ) : Pair :=
  fun a b => ∑ i ∈ A.S, ∑ j ∈ A.S.erase i, correlate (A.kept s i a) (A.kept s j b)

def z (A : World) (s : ℝ) : Cube := fun a b c =>
  ∑ i ∈ A.S, ∑ j ∈ A.S.erase i, ∑ l ∈ (A.S.erase i).erase j,
    triple (A.kept s i a) (A.kept s j b) (A.kept s l c)

lemma second_read (A : World) (s : ℝ) (a b : Hue) :
    Reads (fun t => factor₂ (A.population s t) a b) (A.y s a b) := by
  simp only [count₂,y]
  refine Reads.sum (F:=fun i t => ∑ j ∈ A.S.erase i, A.kept s i a t * A.kept s j b t)
    fun i hi => Reads.sum (F:=fun j t => A.kept s i a t * A.kept s j b t) fun j hj => ?_
  exact read_pair (kept_ok hi s a) (kept_ok (mem_of_mem_erase hj) s b)

lemma third_read (A : World) (s : ℝ) (a b c : Hue) :
    Reads (fun t => factor₃ (A.population s t) a b c) (A.z s a b c) := by
  simp only [count₃,z]
  let u := fun i j l t => A.kept s i a t * A.kept s j b t * A.kept s l c t
  refine Reads.sum (F:=fun i t => ∑ j ∈ A.S.erase i, ∑ l ∈ (A.S.erase i).erase j, u i j l t)
    fun i hi => Reads.sum (F:=fun j t => ∑ l ∈ (A.S.erase i).erase j, u i j l t)
      fun j hj => Reads.sum (F:=u i j) fun l hl => ?_
  exact read_triple (kept_ok hi s a) (kept_ok (mem_of_mem_erase hj) s b)
    (kept_ok (mem_of_mem_erase (mem_of_mem_erase hl)) s c)

theorem observed (A : World) (s : ℝ) :
    Observed (A.population s) (A.means s) (A.y s) (A.z s) :=
  ⟨A.pop_integral s,A.pop_read s,A.second_read s,A.third_read s⟩

end World
end Trio
end Runner
