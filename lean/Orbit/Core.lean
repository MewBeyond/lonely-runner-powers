import Orbit.Stands

noncomputable section
open Finset
namespace Runner

def rowArc (c : ℕ → ℝ) (v : ℕ) (l u : ℝ) :=
  ⋃ j ∈ range v, arc (node c v j + l) (node c v j + u)
def blanket (S : Finset ℕ) (c : ℕ → ℝ) (r : ℕ → ℝ) :=
  ⋃ v ∈ S, rowArc c v (-r v) (r v)
def cores (k h : ℝ) (S : Finset ℕ) (c : ℕ → ℝ) (y : ℝ) :=
  blanket S c (fun v => inner k h v y)

variable {k h a b x y l u : ℝ} {v : ℕ} {S : Finset ℕ} {c : ℕ → ℝ} {r : ℕ → ℝ}

lemma row_mem (hv : 0 < v) :
    x ∈ rowArc c v l u ↔ ∃ n : ℤ, l ≤ x-node c v n ∧ x-node c v n ≤ u := by
  constructor
  · intro h
    obtain ⟨j,_,m,hl,hu⟩ := Set.mem_iUnion₂.mp h
    refine ⟨j+v*m,?_⟩
    rw [node_shift hv];constructor <;> linarith
  rintro ⟨n,hl,hu⟩
  obtain ⟨j,hj,i,rfl⟩ := normalize_node hv n
  rw [node_shift hv] at hl hu
  exact Set.mem_iUnion₂.mpr ⟨j,hj,i,by linarith,by linarith⟩

lemma blanket_mem (hS : PosSet S) : x ∈ blanket S c r ↔
    ∃ v ∈ S, ∃ n : ℤ, |x-node c v n| ≤ r v := by
  constructor
  · intro h
    obtain ⟨v,hv,h⟩ := Set.mem_iUnion₂.mp h
    obtain ⟨i,hl,hu⟩ := (row_mem (hS v hv)).mp h
    exact ⟨v,hv,i,abs_le.mpr ⟨hl,hu⟩⟩
  rintro ⟨v,hv,i,h⟩
  exact Set.mem_iUnion₂.mpr ⟨v,hv,(row_mem (hS v hv)).mpr ⟨i,abs_le.mp h⟩⟩

lemma row_upper (c : ℕ → ℝ) (v : ℕ) (h : l ≤ u) : area (rowArc c v l u) ≤ v*(u-l) := by
  apply le_trans (area_biUnion (range v) _)
  refine le_trans (b:= ∑ _j ∈ range v, (u-l)) (sum_le_sum ?_) ?_
  · intro j _
    refine (arc_upper ..).trans ?_
    rw [add_sub_add_left_eq_sub,max_eq_left (sub_nonneg.mpr h)]
  simp only [sum_const,card_range,nsmul_eq_mul,le_refl]

lemma blanket_upper (S : Finset ℕ) (c : ℕ → ℝ) (hr : ∀ v ∈ S, 0 ≤ r v) :
    area (blanket S c r) ≤ ∑ v ∈ S, v*(2*r v) := by
  refine (area_biUnion S _).trans (sum_le_sum ?_)
  intro v hv
  exact (row_upper c v (neg_le_self (hr v hv))).trans (by rw [sub_neg_eq_add,two_mul])

lemma blanket_grow {s : ℕ → ℝ} (c : ℕ → ℝ) (hS : PosSet S) (h : ∀ v ∈ S, r v ≤ s v) :
    area (blanket S c s) ≤ area (blanket S c r) + ∑ v ∈ S, v*(2*(s v-r v)) := by
  let T := fun v => rowArc c v (-s v) (-r v) ∪ rowArc c v (r v) (s v)
  have g : blanket S c s ⊆ blanket S c r ∪ ⋃ v ∈ S, T v := by
    intro x hx
    obtain ⟨v,hv,n,hv'⟩ := (blanket_mem hS).mp hx
    by_cases hr : |x-node c v n| ≤ r v
    · exact .inl ((blanket_mem hS).mpr ⟨v,hv,n,hr⟩)
    refine .inr (Set.mem_iUnion₂.mpr ⟨v,hv,?_⟩)
    obtain ⟨ha,hb⟩ := abs_le.mp hv'
    rw [abs_le,not_and_or] at hr
    rcases hr with hr|hr
    · exact .inl ((row_mem (hS v hv)).mpr ⟨n,ha,(lt_of_not_ge hr).le⟩)
    exact .inr ((row_mem (hS v hv)).mpr ⟨n,(lt_of_not_ge hr).le,hb⟩)
  refine (area_mono g).trans ((area_union ..).trans (add_le_add le_rfl
    ((area_biUnion S T).trans (sum_le_sum ?_))))
  intro v hv
  refine (area_union ..).trans ((add_le_add (row_upper c v (neg_le_neg (h v hv)))
    (row_upper c v (h v hv))).trans ?_)
  exact le_of_eq (by ring)

end Runner
