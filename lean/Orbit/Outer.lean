import Orbit.Coordinates

noncomputable section
open Finset
namespace Runner

namespace Line

variable {ι : Type*} {V : ι → Prop} {C R : ι → ℝ} {x : ℝ} {I : Finset ι}

def Outer (I : Finset ι) (C R : ι → ℝ) (i : ι) :=
  i ∈ I ∧ ∀ j ∈ I, C j-R j ≤ C i-R i → C i+R i ≤ C j+R j → R j ≤ R i

def AtPoint (I : Finset ι) (V : ι → Prop) (C R : ι → ℝ) (x : ℝ) :=
  ∀ i, i ∈ I ↔ V i ∧ |x - C i| ≤ R i

theorem enlarge {i : ι} (hi : i ∈ I) (C R : ι → ℝ) :
    ∃ j, Outer I C R j ∧ C j-R j ≤ C i-R i ∧ C i+R i ≤ C j+R j := by
  let J := I.filter fun j => C j-R j ≤ C i-R i ∧ C i+R i ≤ C j+R j
  have h : i ∈ J := mem_filter.mpr ⟨hi,le_rfl,le_rfl⟩
  obtain ⟨j,hj,hmax⟩ := exists_max_image J R ⟨i,h⟩
  obtain ⟨hj',hl,hr⟩ := mem_filter.mp hj
  refine ⟨j,⟨hj',?_⟩,hl,hr⟩
  intro w hw h1 h2
  exact hmax w (mem_filter.mpr ⟨hw,h1.trans hl,hr.trans h2⟩)

lemma Outer.mono {i j : ι} (h : AtPoint I V C R x) (hi : Outer I C R i)
    (hj : V j) (hl : C j-R j ≤ C i-R i) (hr : C i+R i ≤ C j+R j) :
    R j ≤ R i := by
  obtain ⟨a,b⟩ := abs_le.mp ((h i).mp hi.1).2
  exact hi.2 j ((h j).mpr ⟨hj,abs_le.mpr ⟨by linarith,by linarith⟩⟩) hl hr

def OutRight (V : ι → Prop) (C R : ι → ℝ) (i : ι) :=
  ∀ j, V j → C j-R j ≤ C i+R i → C i+R i ≤ C j+R j →
    C j+R j = C i+R i ∧ R j ≤ R i

def Meet (C R : ι → ℝ) (x : ℝ) (i j : ι) :=
  C i ≤ x ∧ x ≤ C j ∧ C i-R i < C j-R j ∧ C j-R j ≤ C i+R i ∧
    C i+R i < C j+R j

theorem walk (h : AtPoint I V C R x)
    (hL : ∃ i, Outer I C R i ∧ C i ≤ x) :
    (∃ i ∈ I, C i ≤ x ∧ OutRight V C R i) ∨
    (∃ i j, V i ∧ V j ∧ Meet C R x i j) := by
  classical
  let J := I.filter fun i => Outer I C R i ∧ C i ≤ x
  have hn : J.Nonempty := by
    obtain ⟨i,hi,hix⟩ := hL
    exact ⟨i,mem_filter.mpr ⟨hi.1,hi,hix⟩⟩
  obtain ⟨i,hi,hmax⟩ := exists_max_image J (fun i => C i + R i) hn
  obtain ⟨hi',ho,hl⟩ := mem_filter.mp hi
  obtain ⟨hiv,hxi⟩ := (h i).mp hi'
  by_cases he : OutRight V C R i
  · exact .inl ⟨i,hi',hl,he⟩
  right
  unfold OutRight at he
  push_neg at he
  obtain ⟨j,hj,s,t,he⟩ := he
  have ht : C i+R i < C j+R j := by
    refine t.lt_of_ne ?_
    intro e
    have hw := he e.symm
    have hm := ho.mono h hj (by linarith) t
    linarith
  have start : ∀ l, V l → C i+R i < C l+R l → C i-R i < C l-R l := by
    intro l hd hr
    by_contra! hn
    have hm := ho.mono h hd hn hr.le
    linarith
  rcases le_total x (C j) with hx|hx
  · exact ⟨i,j,hiv,hj,hl,hx,start j hj ht,s,ht⟩
  obtain ⟨_,hr⟩ := abs_le.mp hxi
  have hm : j ∈ I := (h j).mpr ⟨hj,abs_le.mpr ⟨by linarith,by linarith⟩⟩
  obtain ⟨w,hw,ha,hb⟩ := enlarge hm C R
  have hw' := ((h w).mp hw.1).1
  have hxw : x ≤ C w := by
    by_contra! hn
    exact (ht.trans_le hb).not_ge (hmax w (mem_filter.mpr ⟨hw.1,hw,hn.le⟩))
  exact ⟨i,w,hiv,hw',hl,hxw,start w hw' (ht.trans_le hb),ha.trans s,ht.trans_le hb⟩

theorem cover (h : AtPoint I V C R x) (hne : I.Nonempty) :
    (∃ i ∈ I, C i ≤ x ∧ OutRight V C R i) ∨
    (∃ i ∈ I, x ≤ C i ∧ OutRight V (fun j => -C j) R i) ∨
    (∃ i j, V i ∧ V j ∧ Meet C R x i j) := by
  obtain ⟨i,hi⟩ := hne
  obtain ⟨j,hj,-⟩ := enlarge hi C R
  rcases le_total (C j) x with hl|hl
  · rcases walk h ⟨j,hj,hl⟩ with e|e
    · exact .inl e
    exact .inr (.inr e)
  right
  have h' : AtPoint I V (fun i => -C i) R (-x) := by
    intro i
    rw [neg_sub_neg,abs_sub_comm,h i]
  have hj' : Outer I (fun i => -C i) R j :=
    ⟨hj.1,fun w hw hu hv => hj.2 w hw (by linarith) (by linarith)⟩
  rcases walk h' ⟨j,hj',neg_le_neg hl⟩ with ⟨w,hw,hw',he⟩|⟨w,z,hw,hz,u,v,a,b,c⟩
  · exact .inl ⟨w,hw,neg_le_neg_iff.mp hw',he⟩
  exact .inr ⟨z,w,hz,hw,neg_le_neg_iff.mp v,neg_le_neg_iff.mp u,
    by linarith,by linarith,by linarith⟩

end Line
end Runner
