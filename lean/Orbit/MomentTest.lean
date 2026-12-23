import Orbit.Readings

noncomputable section
open Finset
namespace Runner
namespace Trio
open Hue

structure Observed (X : ℝ → Vec) (x : Vec) (y : Pair) (z : Cube) : Prop where
  integral : ∀ t a, ∃ n : ℕ, X t a = n
  first : ∀ a, Reads (fun t => X t a) (x a)
  second : ∀ a b, Reads (fun t => factor₂ (X t) a b) (y a b)
  third : ∀ a b c, Reads (fun t => factor₃ (X t) a b c) (z a b c)

variable {X : ℝ → Vec} {x m : Vec} {y : Pair} {z : Cube} {p : ℝ}

lemma Observed.linear (H : Observed X x y z) :
    Reads (fun t => base (X t)) (base x) :=
  ((Reads.const (5/6)).sub (((H.first both).scale 5).div 6)).sub
    (((H.first one).add (H.first two)).div 3)

lemma Observed.gain (H : Observed X x y z) :
    Reads (fun t => bonus (factor₂ (X t))) (bonus y) := by
  unfold bonus
  refine Reads.sum (F:=fun a t => ∑ b ∈ palette, prize a b * factor₂ (X t) a b) ?_
  exact fun a _ => Reads.sum (F:=fun b t => prize a b * factor₂ (X t) a b)
    fun b _ => (H.second a b).scale _

lemma Observed.cost (H : Observed X x y z) :
    Reads (fun t => penalty (factor₂ (X t)) (factor₃ (X t))) (penalty y z) := by
  have a := ((H.second one two).div 6).add ((H.third both both both).div 24)
  have b := a.add (((H.third both both one).add (H.third both both two)).div 12)
  have c := b.add (((H.third both one one).add (H.third both two two)).div 24)
  exact c.add (((H.third one one one).add (H.third two two two)).div 432)

lemma Observed.bound (H : Observed X x y z)
    (hb : Reads (fun t => blank (X t one) (X t two) (X t both)) p) :
    base x + bonus y - penalty y z ≤ p := by
  refine ((H.linear.add H.gain).sub H.cost).le hb fun t => ?_
  rw [factorial]
  obtain ⟨i,hi⟩ := H.integral t one
  obtain ⟨j,hj⟩ := H.integral t two
  obtain ⟨l,hl⟩ := H.integral t both
  rw [hi,hj,hl]
  exact minorant i j l

lemma base_anti (h : ∀ a, x a ≤ m a) : base m ≤ base x := by
  unfold base
  linarith only [h one,h two,h both]

theorem moment_transfer {Y : Pair} {P : ℝ} (H : Observed X x y z)
    (hb : Reads (fun t => blank (X t one) (X t two) (X t both)) p)
    (he : p ≤ P+collision)
    (ha : (m one+m two)/2 = aim)
    (hx : m one+m both ≤ level+collision) (hy : m two+m both ≤ level+collision)
    (h1 : ∀ a, x a ≤ m a)
    (h2 : ∀ a b, square m a b ≤ Y a b+dust)
    (h3 : bonus Y ≤ bonus y + 7/12*(2*level*collision+dust))
    (h4 : ∀ a b, y a b ≤ square m a b+dust)
    (h5 : ∀ a b c, z a b c ≤ cube m a b c+dust) :
    1/1000 < P := by
  have h6 := plain_slack ha hx hy
  rw [← ordinary] at h6
  have h7 := penalty_le h4 h5
  have h8 := bonus_le h2
  have h9 := H.bound hb
  have h10 := base_anti h1
  simp only [level,collision,dust] at he h3 h6 h7 h8
  linarith only [he,h3,h6,h7,h8,h9,h10]

end Trio
end Runner
