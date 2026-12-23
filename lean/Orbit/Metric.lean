import Orbit.Circle

noncomputable section
open Finset
namespace Runner
open MeasureTheory

/-- Minimum distance in the original, unscaled units. -/
def clearance (S : Finset ℕ) (x : ℝ) :=
  if h : S.Nonempty then S.inf' h (fun v => wrap (v*x)) else 0

def ML (S : Finset ℕ) := sSup (Set.range (clearance S))

variable {S : Finset ℕ} {x k l : ℝ} {c : ℕ → ℝ}

lemma wrap_min (x : ℝ) : IsLeast (Set.range fun n : ℤ => |x-n|) (wrap x) :=
  ⟨⟨round x,rfl⟩,by rintro _ ⟨n,rfl⟩;exact wrap_le x n⟩

lemma good_exact (hk : 0 < k) : x ∈ good k S c l ↔
    ∀ v ∈ S, ∀ n : ℤ, l/(2*k) < |v*x-c v-n| := by
  constructor
  · intro h v hv n
    exact ((div_lt_iff₀ (by positivity : 0 < 2*k)).mpr
      (by rw [mul_comm];exact h v hv : l < wrap (v*x-c v)*(2*k))).trans_le (wrap_le _ n)
  intro h v hv
  rw [distV,mul_comm]
  exact (div_lt_iff₀ (by positivity : 0 < 2*k)).mp (h v hv (round (v*x-c v)))

lemma survival_period (hk : 0 < k) (S : Finset ℕ) (c : ℕ → ℝ) (l : ℝ) :
    survival k S c l = volume.real {x : ℝ | x ∈ Set.Ico 0 1 ∧
      ∀ v ∈ S, ∀ n : ℤ, l/(2*k) < |v*x-c v-n|} := by
  have eq : good k S c l = {x : ℝ | ∀ v ∈ S, ∀ n : ℤ, l/(2*k) < |v*x-c v-n|} :=
    Set.ext fun _ => good_exact hk
  rw [survival,area,eq]
  exact measureReal_congr (Ioo_ae_eq_Ico.inter Filter.EventuallyEq.rfl)

lemma clearance_cont (hs : S.Nonempty) : Continuous (clearance S) := by
  unfold clearance
  simp only [dif_pos hs]
  exact Continuous.finset_inf'_apply (f:=fun (v : ℕ) x => wrap (v*x)) hs
    fun v _ => wrap_cont.comp (by fun_prop : Continuous fun x : ℝ => v*x)

lemma clearance_turn (hs : S.Nonempty) (x : ℝ) :
    clearance S x = clearance S (Int.fract x) := by
  simp only [clearance,dif_pos hs]
  apply Finset.inf'_congr hs rfl
  intro v _
  have eq : v*x = v*Int.fract x + ↑((v:ℤ)*⌊x⌋) := by
    push_cast
    rw [← mul_add,Int.fract_add_floor]
  rw [eq,wrap_shift]

lemma ML_attained (hs : S.Nonempty) : ∃ t ∈ Set.Icc (0:ℝ) 1,
    clearance S t = ML S ∧ ∀ x, clearance S x ≤ ML S := by
  obtain ⟨x,hx,h⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr zero_le_one)
    (clearance_cont hs).continuousOn
  have hm : ∀ t, clearance S t ≤ clearance S x := fun t =>
    (clearance_turn hs _).trans_le (h ⟨Int.fract_nonneg t,(Int.fract_lt_one t).le⟩)
  have he : IsGreatest (Set.range (clearance S)) (clearance S x) :=
    ⟨⟨x,rfl⟩,by rintro _ ⟨t,rfl⟩;exact hm t⟩
  exact ⟨x,hx,he.csSup_eq.symm,fun t => (hm t).trans_eq he.csSup_eq.symm⟩

lemma ML_of_survival (hs : S.Nonempty) (hk : 0 < k) (h : 0 < survival k S 0 l) :
    l < 2*k*ML S := by
  obtain ⟨x,-,hx⟩ := surv_witness h
  obtain ⟨-,-,-,hm⟩ := ML_attained hs
  have q : l/(2*k) < clearance S x := by
    rw [clearance,dif_pos hs,lt_inf'_iff]
    intro v hv
    simpa using (good_exact hk).mp hx v hv (round (v*x))
  rw [mul_comm]
  exact (div_lt_iff₀ (by positivity : 0 < 2*k)).mp (q.trans_le (hm x))

end Runner
