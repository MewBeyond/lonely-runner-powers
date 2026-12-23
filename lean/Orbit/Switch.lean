import Orbit.GridHits

noncomputable section
open Finset
namespace Runner
namespace Trio

variable {α β : Type*}
    {ι : Type*} {I : Finset ι} {F : α → ℝ} {G : ι → α → ℝ}

def Listens (F : α → ℝ) (I : Finset ι) (G : ι → α → ℝ) : Prop :=
  ∀ x y, (∀ i ∈ I, G i x = G i y) → F x = F y

lemma Listens.contra (h : Listens F I G) {x y : α} (he : F x ≠ F y) :
    ∃ i ∈ I, G i x ≠ G i y := by
  by_contra! hu
  exact he (h x y hu)

lemma Listens.adapt (h : Listens F I G) (u : β → α) :
    Listens (fun x => F (u x)) I (fun i x => G i (u x)) := fun x y => h (u x) (u y)

lemma Listens.tame [MeasurableSpace α] (h : Listens F I G) (hg : ∀ i ∈ I, Tame (G i))
    (ha : ∀ i ∈ I, ∀ x, G i x=0 ∨ G i x=1) (hf : ∀ x, F x=0 ∨ F x=1) :
    Tame F := by
  classical
  let m := fun x => I.filter (fun i => G i x=1)
  let S := I.powerset.filter (fun A => ∃ x, m x=A ∧ F x=1)
  have he : {x | F x=1} = ⋃ A ∈ S, ⋂ i ∈ I, {x | G i x = bit (i ∈ A)} := by
    ext x
    constructor
    · intro hx
      refine Set.mem_iUnion₂.mpr ⟨m x,mem_filter.mpr
        ⟨mem_powerset.mpr (filter_subset ..),x,rfl,hx⟩,?_⟩
      apply Set.mem_iInter₂.mpr
      intro i hi
      change G i x = _
      have hm : i ∈ m x ↔ G i x=1 := by simp [m,hi]
      rw [hm]
      rcases ha i hi x with e|e <;> simp [e,bit]
    intro hx
    obtain ⟨A,ha',g⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨_,y,rfl,hy⟩ := mem_filter.mp ha'
    refine (h x y fun i hi => ?_).trans hy
    have hm : i ∈ m y ↔ G i y=1 := by simp [m,hi]
    have e : G i x = bit (i ∈ m y) := Set.mem_iInter₂.mp g i hi
    rw [e,hm]
    rcases ha i hi y with e|e <;> simp [e,bit]
  have hs : MeasurableSet {x | F x=1} := by
    rw [he]
    exact MeasurableSet.biUnion S.countable_toSet fun _ _ =>
      MeasurableSet.biInter I.countable_toSet fun i hi =>
        measurableSet_eq_fun (hg i hi).meas measurable_const
  have e : F = {x | F x=1}.indicator (fun _ => (1:ℝ)) := by
    funext x
    rcases hf x with g|g <;> simp [Set.indicator,g]
  exact ⟨by rw [e];exact measurable_const.indicator hs,
    1,fun x => by rcases hf x with g|g <;> norm_num [g]⟩

end Trio
end Runner
