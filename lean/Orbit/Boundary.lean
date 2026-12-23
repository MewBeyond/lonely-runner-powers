import Orbit.Switch

noncomputable section
open Finset
namespace Runner
namespace Trio

/-- Expected and grid weight of a majorant for a boundary layer. -/
structure Layer (C δ : ℝ) (E : Signal) : Prop where
  ok : Tame E
  per : Function.Periodic E 1
  nn : ∀ x, 0 ≤ E x
  avg : mean E ≤ 4*C*δ
  grid : ∀ d : ℕ, 0 < d → δ=1/(d:ℝ) → ∀ x, gridSum d E x ≤ 24*C

def Changes (F E : Signal) (δ : ℝ) : Prop :=
  ∀ x y, |x-y| ≤ δ → F x ≠ F y → 1 ≤ E x

structure Local (C : ℝ) (F : Signal) : Prop where
  ok : Tame F
  per : Function.Periodic F 1
  binary : alternative F
  layer : ∀ δ, 0 ≤ δ → ∃ E, Layer C δ E ∧ Changes F E δ

variable {C C' δ x y u r : ℝ} {n d : ℕ} {F E : Signal}

lemma Local.nn (h : Local C F) (x : ℝ) : 0 ≤ F x := by
  rcases h.binary x with g|g <;> norm_num [g]
lemma Local.le (h : Local C F) (x : ℝ) : F x ≤ 1 := by
  rcases h.binary x with g|g <;> norm_num [g]

lemma Layer.looser (h : Layer C δ E) (hd : 0 ≤ δ) (hc : C ≤ C') :
    Layer C' δ E :=
  { h with
    avg := h.avg.trans (by gcongr)
    grid := fun d a b x => (h.grid d a b x).trans (by gcongr) }

lemma Local.looser (h : Local C F) (hc : C ≤ C') : Local C' F :=
  { h with
    layer := fun δ hd => by
      obtain ⟨E,h1,h2⟩ := h.layer δ hd
      exact ⟨E,h1.looser hd hc,h2⟩ }

lemma Layer.sum {ι : Type*} {I : Finset ι} {A : ι → ℝ} {G : ι → Signal}
    (h : ∀ i ∈ I, Layer (A i) δ (G i)) :
    Layer (∑ i ∈ I, A i) δ (fun x => ∑ i ∈ I, G i x) where
  ok := Tame.sum fun i g => (h _ g).ok
  per x := sum_congr rfl fun i g => (h _ g).per x
  nn x := sum_nonneg fun i g => (h _ g).nn x
  avg := by
    rw [(Reads.sum (F:=G) (fun i g => read (h i g).ok)).at_mean,mul_sum,sum_mul]
    exact sum_le_sum fun _ g => (h _ g).avg
  grid d hd he x := by
    unfold gridSum
    rw [sum_comm,mul_sum]
    exact sum_le_sum fun _ g => (h _ g).grid d hd he x

lemma Local.compose {ι : Type*} {I : Finset ι} {A : ι → ℝ} {G : ι → Signal}
    (h : ∀ i ∈ I, Local (A i) (G i))
    (hf : alternative F) (hl : Listens F I G) :
    Local (∑ i ∈ I, A i) F where
  ok := hl.tame (fun _ g => (h _ g).ok) (fun _ g => (h _ g).binary) hf
  per x := hl _ _ fun _ g => (h _ g).per x
  binary := hf
  layer δ hd := by
    choose! K hK hk using fun i g => (h i g).layer _ hd
    refine ⟨_,Layer.sum hK,?_⟩
    intro x y he hne
    obtain ⟨i,hi,hn⟩ := hl.contra hne
    exact (hk i hi x y he hn).trans (single_le_sum
      (f:=fun j => K j x) (fun j hj => (hK j hj).nn x) hi)

def endLayer (n : ℕ) (u r δ : ℝ) : Signal := fun x =>
  pulseAt n (u-r) (n*δ) x + pulseAt n (u+r) (n*δ) x

lemma end_layer (hn : 0 < n) (u r : ℝ) (hd : 0 ≤ δ) :
    Layer n δ (endLayer n u r δ) where
  ok := (pulse_ok ..).add (pulse_ok ..)
  per := (pulse_per _ _ _).add (pulse_per _ _ _)
  nn x := add_nonneg (bit_nn _) (bit_nn _)
  avg := by
    unfold endLayer
    rw [((read (pulse_ok ..)).add (read (pulse_ok ..))).at_mean]
    have hu : 0 ≤ n*δ := by positivity
    linarith only [pulse_upper hn (u-r) hu,pulse_upper hn (u+r) hu]
  grid d g e x := by
    simp only [gridSum,endLayer,e,mul_one_div,sum_add_distrib]
    exact (add_le_add (grid_pulse hn g (u-r) x) (grid_pulse hn g (u+r) x)).trans_eq (by ring)

lemma pulse_changes (n : ℕ) (u r δ : ℝ) :
    Changes (pulseAt n u r) (endLayer n u r δ) δ := by
  intro x y h hg
  have h1 : |n*x-u-(n*y-u)| ≤ (n:ℝ)*δ := by
    rw [sub_sub_sub_cancel_right,← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  have hu : |wrap (n*x-u)-r| ≤ n*δ := by
    by_cases ha : wrap (n*x-u) ≤ r
    · have hb : ¬wrap (n*y-u) ≤ r := fun h0 => hg ((bit_on ha).trans (bit_on h0).symm)
      rw [abs_sub_comm] at h1
      rw [abs_of_nonpos (sub_nonpos.mpr ha)]
      linarith only [hb,(wrap_diff _ _).trans h1]
    have hb : wrap (n*y-u) ≤ r := by
      by_contra h0
      exact hg ((bit_off ha).trans (bit_off h0).symm)
    rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge ha))]
    linarith only [hb,(wrap_diff _ _).trans h1]
  unfold wrap at hu
  let a := round (n*x-u)
  rcases le_total (n*x-u-(a:ℝ)) 0 with q|q
  · rw [abs_of_nonpos q,abs_sub_comm] at hu
    have h2 : wrap (n*x-(u-r)) ≤ n*δ :=
      (wrap_le _ a).trans (by convert hu using 2;unfold a;ring)
    exact le_add_of_le_of_nonneg (bit_on h2).ge (bit_nn _)
  rw [abs_of_nonneg q] at hu
  have h2 : wrap (n*x-(u+r)) ≤ n*δ :=
    (wrap_le _ a).trans (by convert hu using 2;unfold a;ring)
  exact le_add_of_nonneg_of_le (bit_nn _) (bit_on h2).ge

lemma pulse_local (hn : 0 < n) (u r : ℝ) : Local n (pulseAt n u r) :=
  ⟨pulse_ok ..,pulse_per _ _ _,fun _ => bit_cases _,
    fun δ hd => ⟨_,end_layer hn u r hd,pulse_changes n u r δ⟩⟩

end Trio
end Runner
