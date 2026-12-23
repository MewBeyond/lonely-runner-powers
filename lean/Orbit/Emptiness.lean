import Orbit.Population

noncomputable section
open Finset
namespace Runner
namespace Trio
open Hue
namespace World
variable (A : World)

def proportion := survival A.k A.S A.c level
def emptySide (s : ℝ) (b : Bool) (t : ℝ) :=
  bit (A.population s t (firstOnly b)+A.population s t both=0)
def emptyBoth (s : ℝ) (t : ℝ) :=
  blank (A.population s t one) (A.population s t two) (A.population s t both)

lemma unhit (s : ℝ) (b : Bool) :
    Reads (fun x => chi (good A.k A.S A.c level) (x+lag s b)) A.proportion := by
  have h1 := good_meas A.k A.S A.c level
  have h2 : Reads (chi (good A.k A.S A.c level)) A.proportion :=
    ⟨Tame.of_chi h1,(area_turn h1).symm⟩
  refine h2.translate (fun x => ?_) _
  have he : x+1 ∈ good A.k A.S A.c level ↔ x ∈ good A.k A.S A.c level := by
    simp only [good,Set.mem_setOf_eq,show (1:ℝ) = ↑(1:ℤ) from Int.cast_one.symm,distV_per]
  by_cases hx : x ∈ good A.k A.S A.c level
  · exact (chi_pos (he.mpr hx)).trans (chi_pos hx).symm
  exact (chi_out (mt he.mp hx)).trans (chi_out hx).symm

lemma empty_ok (s : ℝ) (b : Bool) : Tame (A.emptySide s b) := by
  let f := fun t => A.population s t (firstOnly b)+A.population s t both
  have h : Tame f := (A.pop_read s (firstOnly b)).ok.add (A.pop_read s both).ok
  have e : A.emptySide s b = chi {t | f t = 0} := by
    funext t
    by_cases hu : f t = 0
    · exact (bit_on hu).trans (chi_pos hu).symm
    exact (bit_off hu).trans (chi_out hu).symm
  rw [e]
  exact Tame.of_chi (measurableSet_eq_fun h.meas measurable_const)

lemma empty_le (s : ℝ) (b : Bool) (x : ℝ) :
    A.emptySide s b x ≤ chi (good A.k A.S A.c level) (x+lag s b)+A.pairs s x := by
  have hn : 0 ≤ chi (good A.k A.S A.c level) (x+lag s b) := by
    rcases chi_cases (good A.k A.S A.c level) (x+lag s b) with h|h <;> norm_num [h]
  rcases le_or_gt 1 (A.pairs s x) with h|h
  · exact (bit_le _).trans (le_add_of_nonneg_of_le hn h)
  by_cases hu : x+lag s b ∈ good A.k A.S A.c level
  · rw [chi_pos hu];exact (bit_le _).trans (le_add_of_nonneg_right (A.pairs_nn s x))
  unfold good at hu
  simp only [Set.mem_setOf_eq] at hu
  push Not at hu
  obtain ⟨i,hi,g⟩ := hu
  have e := bit_sum_of_hit (represents h hi ((A.hit_eq ..).mpr g))
  rw [← pop_eq] at e
  rw [emptySide,bit_off (zero_lt_one.trans_le e).ne']
  exact add_nonneg hn (A.pairs_nn s x)

lemma empty_read (s : ℝ) :
    Reads (A.emptyBoth s) ((mean (A.emptySide s false)+mean (A.emptySide s true))/2) :=
  ((read (A.empty_ok s false)).add (read (A.empty_ok s true))).div _

lemma empty_bound (s : ℝ) : mean (A.emptyBoth s) ≤ A.proportion+collision := by
  have h (b : Bool) : mean (A.emptySide s b) ≤ A.proportion+collision :=
    ((read (A.empty_ok s b)).le ((A.unhit s b).add (A.pairs_read s))
      (A.empty_le s b)).trans (add_le_add le_rfl (A.collision_bound s))
  rw [(A.empty_read s).at_mean]
  linarith only [h false,h true]

lemma side_union (s : ℝ) (b : Bool) :
    1-(A.means s (firstOnly b)+A.means s both) ≤ mean (A.emptySide s b) := by
  refine ((Reads.const 1).sub ((A.pop_read s (firstOnly b)).add
    (A.pop_read s both))).le (read (A.empty_ok s b)) (fun t => ?_)
  obtain ⟨m,hm⟩ := A.pop_integral s t (firstOnly b)
  obtain ⟨n,hn⟩ := A.pop_integral s t both
  by_cases h : m+n=0
  · rw [emptySide,hm,hn,← Nat.cast_add,h,Nat.cast_zero,bit_on rfl,sub_zero]
  refine le_trans ?_ (bit_nn _)
  rw [hm,hn,← Nat.cast_add,sub_nonpos]
  exact_mod_cast Nat.pos_of_ne_zero h

lemma small_union {s : ℝ} (hm : A.singles s ≤ aim) (hu : A.raw s both ≤ 1/2) :
    1/1000 < A.proportion := by
  have hl := A.side_union s false
  have hr := A.side_union s true
  have hb := A.empty_bound s
  rw [(A.empty_read s).at_mean] at hb
  unfold singles aim at hm
  unfold collision at hb
  simp only [firstOnly,if_true,Bool.false_eq_true,if_false] at hl hr
  linarith only [hl,hr,hb,hm,hu,A.means_le s one,A.means_le s two,A.means_le s both]

end World
end Trio
end Runner
