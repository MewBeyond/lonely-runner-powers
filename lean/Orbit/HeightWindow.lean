import Orbit.ProjectiveHeights

noncomputable section
open Finset
namespace Runner
namespace Trio
open Slot

def shortSet (S : Finset ℕ) (X : ℝ) := (project S).filter fun u => (span₃ u:ℝ) ≤ X
def plainBox (T : ℕ) : Finset Cell := project (Icc 1 T)
def sectionSet (S : Finset ℕ) (T : ℕ) :=
  (project S).filter fun u => span₃ u ≤ T

variable {T h : ℕ} {S : Finset ℕ} {X Y : ℝ} {u v : Cell}
lemma short_iff : u ∈ shortSet S X ↔ u ∈ project S ∧ (span₃ u:ℝ) ≤ X := mem_filter
lemma section_iff : u ∈ sectionSet S T ↔ u ∈ project S ∧ span₃ u ≤ T := mem_filter

lemma project_card (S : Finset ℕ) : (project S).card = S.card^3 := by
  simp only [project,card_product]
  ring

lemma plainBox_card (T : ℕ) : (plainBox T).card = T^3 := by
  rw [plainBox,project_card,Nat.card_Icc,Nat.add_sub_cancel]
lemma section_box (hs : PosSet S) (hu : u ∈ sectionSet S T) :
    lowered u ∈ plainBox T := by
  obtain ⟨g,e⟩ := section_iff.mp hu
  have hp := project_pos hs g
  rw [hp.span] at e
  exact mem_project.mpr fun a => mem_Icc.mpr ⟨hp.lower a,(coord_top _ _).trans e⟩

lemma section_inj (hs : PosSet S) (hu : u ∈ project S)
    (e : u.1=v.1) (g : lowered u = lowered v) : u=v := by
  have h1 : gcd₃ u * (lowered u).1 = u.1 := congrArg Prod.fst (scale_lowered u)
  have h2 : gcd₃ v * (lowered v).1 = v.1 := congrArg Prod.fst (scale_lowered v)
  rw [← g,← e,← h1] at h2
  have hh := Nat.eq_of_mul_eq_mul_right ((project_pos hs hu).lower x) h2
  exact (scale_lowered u).symm.trans ((congrArg₂ scale₃ hh.symm g).trans (scale_lowered v))

lemma section_crude (hs : PosSet S) (T : ℕ) :
    (sectionSet S T).card ≤ S.card*T^3 := by
  rw [← plainBox_card,← card_product]
  refine card_le_card_of_injOn (fun u => (u.1,lowered u)) ?_ ?_
  · exact fun _ hu => mem_product.mpr
      ⟨mem_project.mp (section_iff.mp hu).1 x,section_box hs hu⟩
  exact fun _ hu _ _ e => section_inj hs (section_iff.mp hu).1
    (congrArg (fun p : ℕ × Cell => p.1) e) (congrArg (fun p : ℕ × Cell => p.2) e)

lemma encoded_pos (S : Finset ℕ) : PosSet (S.image (code S)) := by
  intro _ hu
  obtain ⟨v,_,rfl⟩ := mem_image.mp hu
  exact code_pos ..

lemma section_bound (hs : PosSet S) (H : ValGap h S) (hh : 0<h) (hY : 0≤Y) (hy : X ≤ Y^h) :
    (shortSet S X).card ≤ (sectionSet (S.image (code S)) ⌊Y⌋₊).card := by
  refine card_le_card_of_injOn (compressed S) ?_ ((compressed_inj hs).mono
    (show (shortSet S X : Set Cell) ⊆ ↑(project S) from fun _ hu => (short_iff.mp hu).1))
  intro u hu
  obtain ⟨hu,g⟩ := short_iff.mp hu
  refine section_iff.mpr ⟨mem_project.mpr fun a => ?_,Nat.le_floor ?_⟩
  · rw [at_compressed];exact mem_image_of_mem _ (mem_project.mp hu a)
  exact le_of_pow_le_pow_left₀ hh.ne' hY
    ((show (span₃ (compressed S u):ℝ)^h ≤ span₃ u by exact_mod_cast compressed_height H hs hu).trans
      (g.trans hy))

lemma count_four (hs : PosSet S) (H : ValGap 4 S) (hx : 0 ≤ X) :
    ((shortSet S X).card:ℝ) ≤ S.card * X^(3/4:ℝ) := by
  have hh := (section_bound hs H (by decide) (by positivity) (root4 hx).symm.le).trans
    (section_crude (encoded_pos S) _)
  rw [card_image_of_injOn (code_inj hs)] at hh
  refine (Nat.cast_le.mpr hh).trans ?_
  rw [Nat.cast_mul,Nat.cast_pow,show X^(3/4:ℝ)=(X^(1/4:ℝ))^3 from wt_root hx]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (Nat.floor_le (by positivity)) _) (by positivity)

end Trio
end Runner
