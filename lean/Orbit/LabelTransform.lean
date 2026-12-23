import Orbit.MixedWaves

noncomputable section
open Finset
namespace Runner
open scoped ComplexConjugate

def charAvg (v : ℕ) (f : ℕ → ℝ) (i : ℕ) :=
  (∑ n ∈ range v, (f n:ℂ) * rootC v ↑(n*i)) / v
def labelMean (v : ℕ) (f : ℕ → ℝ) := (∑ n ∈ range v, f n) / v

/-- The same label family may be read modulo any whole turn. -/
structure Labels (D v : ℕ) (f : ℕ → ℝ) : Prop extends Stable D v f where
  lo : ∀ n, 0 ≤ f n
  hi : ∀ n, f n ≤ 1

variable {v w D i j n m : ℕ} {f : ℕ → ℝ}

lemma Labels.mean_nn (H : Labels D v f) : 0 ≤ labelMean v f :=
  div_nonneg (sum_nonneg fun _ _ => H.lo _) (Nat.cast_nonneg _)
lemma Labels.mean_le (hv : 0 < v) (H : Labels D v f) : labelMean v f ≤ 1 := by
  unfold labelMean
  rw [div_le_iff₀ (by positivity)]
  simpa using (sum_le_sum (s:=range v) fun n _ => H.hi n)

lemma charAvg_zero (v : ℕ) (f : ℕ → ℝ) : charAvg v f 0 = (labelMean v f:ℂ) := by
  simp [charAvg,labelMean,rootC]

lemma charAvg_stable (hv : 0 < v) (H : Stable D v f) : Stable D v (charAvg v f) where
  congr i j h := by
    unfold charAvg
    congr 1
    exact sum_congr rfl fun n _ => by rw [rootC_congr hv (h.mul_left n).dvd]
  perm t ht i := by
    let g := fun n : ℕ => (f n:ℂ) * rootC v ↑(n*i)
    have e : ∀ n m, n ≡ m [MOD v] → g n = g m := by
      intro n m h
      unfold g
      rw [H.congr n m h,rootC_congr hv (h.mul_right i).dvd]
    unfold charAvg
    congr 1
    refine Eq.trans ?_ (sum_mult_index g v e ht)
    exact sum_congr rfl fun n _ => by
      unfold g;rw [H.perm t ht,mul_left_comm,mul_assoc]

lemma char_orth (hv : 0 < v) (hn : n ∈ range v) (hm : m ∈ range v) :
    ∑ i ∈ range v, rootC v ↑(n*i) * conj (rootC v ↑(m*i)) =
      if n=m then (v:ℂ) else 0 := by
  have he (i : ℕ) : rootC v ↑(n*i) * conj (rootC v ↑(m*i)) =
      rootC v ((i:ℤ)*(n-m)) := by
    rw [← rootC_neg,← rootC_add]
    push_cast
    congr 1
    ring
  have hg : (v:ℤ) ∣ (n:ℤ)-m ↔ n=m := by
    rw [← Nat.modEq_iff_dvd]
    exact ⟨fun h => (h.eq_of_lt_of_lt (mem_range.mp hm) (mem_range.mp hn)).symm,
      fun h => by rw [h]⟩
  simp_rw [he]
  simp only [rootC_total hv,hg]

lemma rotateSum {A B C R : Type*} [AddCommMonoid R]
    (s : Finset A) (t : Finset B) (u : Finset C) (g : A → B → C → R) :
    (∑ x ∈ s, ∑ y ∈ t, ∑ z ∈ u, g x y z) =
      ∑ y ∈ t, ∑ z ∈ u, ∑ x ∈ s, g x y z := by
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

lemma char_totals (hv : 0 < v) (f : ℕ → ℝ) :
    ∑ i ∈ range v, ‖charAvg v f i‖^2 = (∑ n ∈ range v, (f n)^2) / v := by
  let A := fun n m i : ℕ => rootC v ↑(n*i) * conj (rootC v ↑(m*i))
  have h0 : (v:ℂ) ≠ 0 := by exact_mod_cast hv.ne'
  have he (i : ℕ) : ((‖charAvg v f i‖^2:ℝ):ℂ) =
      (∑ n ∈ range v, ∑ m ∈ range v, ((f n:ℂ)*f m) * A n m i) / (v*v:ℂ) := by
    rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
    simp only [charAvg,map_div₀,map_natCast,map_sum,map_mul,Complex.conj_ofReal,div_mul_div_comm,
      sum_mul_sum]
    congr 1
    refine sum_congr rfl fun n _ => sum_congr rfl fun m _ => ?_
    unfold A;ring
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_sum]
  simp_rw [he]
  rw [← sum_div,rotateSum]
  have hg (n : ℕ) (hn : n ∈ range v) :
      ∑ m ∈ range v, ∑ i ∈ range v, ((f n:ℂ)*f m) * A n m i =
        ((f n ^ 2:ℝ):ℂ)*v := by
    simp_rw [← mul_sum]
    rw [sum_eq_single_of_mem n hn]
    · unfold A
      rw [char_orth hv hn hn,if_pos rfl,Complex.ofReal_pow,pow_two]
    intro m hm h
    unfold A
    rw [char_orth hv hn hm,if_neg (Ne.symm h),mul_zero]
  rw [sum_congr rfl hg,← sum_mul]
  field_simp

lemma Labels.parseval (hv : 0 < v) (h : Labels D v f) :
    ∑ i ∈ range v, ‖charAvg v f i‖^2 ≤ 1 := by
  rw [char_totals hv,div_le_iff₀ (by positivity)]
  have e (n : ℕ) : (f n)^2 ≤ 1 := by nlinarith [h.lo n,h.hi n]
  simpa using sum_le_sum (s:=range v) fun i _ => e i

end Runner
