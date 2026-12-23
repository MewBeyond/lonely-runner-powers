import Orbit.Layer

noncomputable section
open Finset
namespace Runner

variable {s t S T P D : Finset ℕ} {p i j : ℕ} {thin : Bool} {E : Finset (ℕ × ℕ)}
    {x y : ℕ → ℝ} {M : ℝ}

def drift (p n i j : ℕ) :=
  (ord p i < n ∧ ord p j < n) ∨ (n < ord p i ∧ n < ord p j)

instance (p n i j : ℕ) : Decidable (drift p n i j) := by unfold drift; infer_instance

lemma local_loss {I : Finset ℕ} {p : ℕ} {m : ℕ → ℕ → ℝ}
    (hn : ∀ i ∈ s, ∀ j ∈ t, 0 ≤ m i j)
    (hs : ∀ i ∈ s, ord p i ∈ I) (ht : ∀ j ∈ t, ord p j ∈ I)
    {n : ℕ} (a : box (I.filter (· < n)) (I.filter (· < n)) (cell s t (ord p) m) ≤ waste p)
    (b : box (I.filter (n < ·)) (I.filter (n < ·)) (cell s t (ord p) m) ≤ waste p) :
    ∑ i ∈ s, ∑ j ∈ t, (if drift p n i j then m i j else 0) ≤ waste p + waste p := by
  rw [box_lift] at a b
  unfold box at a b
  simp only [sum_filter] at a b
  refine le_trans ?_ (add_le_add a b)
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  have it (P : Prop) [Decidable P] (f : ℕ → ℝ) :
      (if P then ∑ j ∈ t, f j else 0) = ∑ j ∈ t, if P then f j else 0 := by
    by_cases h : P <;> simp [h]
  simp only [mem_filter,hs i hi,true_and,it]
  rw [← sum_add_distrib]
  refine sum_le_sum fun j hj => ?_
  simp only [ht j hj,true_and]
  unfold drift
  have hm := hn i hi j hj
  split_ifs <;> first | linarith | omega

lemma Win.medians (H : Win thin E S T P s t D x y M) (hP : Primes P) :
    ∃ n : ℕ → ℕ, ∀ p ∈ P \ D,
      (∑ i ∈ s, ∑ j ∈ t,
        if drift p (n p) i j then mass (pay thin E P D) x y M i j else 0)
          ≤ waste p + waste p := by
  have h : ∀ p ∈ P \ D, ∃ n,
      (∑ i ∈ s, ∑ j ∈ t,
        if drift p n i j then mass (pay thin E P D) x y M i j else 0)
          ≤ waste p + waste p := by
    intro p hp
    obtain ⟨hp,hd⟩ := mem_sdiff.mp hp
    obtain ⟨hh,he⟩ := H.rule hP hp hd
    obtain ⟨n,ha,hb⟩ := (H.level_grid p).choose_cut hh he
    exact ⟨n,local_loss H.mass_nn (fun _ hi => mem_union_left _ (mem_image_of_mem _ hi))
      (fun _ hj => mem_union_right _ (mem_image_of_mem _ hj)) ha hb⟩
  choose! n hn using h
  exact ⟨n,hn⟩

def clean (s t P D : Finset ℕ) (E : Finset (ℕ × ℕ)) (n : ℕ → ℕ) :=
  (s ×ˢ t).filter fun e => e ∈ E ∧ ∀ p ∈ P \ D, ¬drift p (n p) e.1 e.2

lemma Win.retain (H : Win thin E S T P s t D x y M) (hP : Primes P) :
    ∃ n : ℕ → ℕ, (72/100:ℝ) ≤ ∑ e ∈ clean s t P D E n, mass (pay thin E P D) x y M e.1 e.2 := by
  obtain ⟨n,hn⟩ := H.medians hP
  let m := mass (pay thin E P D) x y M
  let X := s ×ˢ t
  let f := fun (p : ℕ) (e : ℕ × ℕ) => if drift p (n p) e.1 e.2 then m e.1 e.2 else 0
  have ha : (∑ e ∈ X, m e.1 e.2) = 1 := by
    unfold X m
    rw [sum_product,sum_congr rfl H.row,prob_sum H.xl]
  have hb : ∑ e ∈ X, ∑ p ∈ P \ D, f p e ≤ 28/100 := by
    rw [sum_comm]
    refine le_trans ?_ (deletion_budget (hP.sub (sdiff_subset (s:=P) (t:=D))))
    apply sum_le_sum
    intro p hp
    rw [sum_product]
    exact hn p hp
  let A := clean s t P D E n
  have hc : (∑ e ∈ A, m e.1 e.2) + ∑ e ∈ X, ∑ p ∈ P \ D, f p e ≥ 1 := by
    rw [← ha]
    unfold A clean
    rw [sum_filter,← sum_add_distrib]
    refine sum_le_sum ?_
    intro e he
    have hm := H.mass_nn e.1 (mem_product.mp he).1 e.2 (mem_product.mp he).2
    have hf : ∀ p ∈ P \ D, 0 ≤ f p e := by
      intro p _
      unfold f m
      split
      · exact hm
      exact le_rfl
    split
    · exact le_add_of_nonneg_right (sum_nonneg hf)
    · rename_i hh
      rw [zero_add]
      by_cases h : e ∈ E
      · have he : ¬∀ p ∈ P \ D, ¬ drift p (n p) e.1 e.2 := fun z => hh ⟨h,z⟩
        push Not at he
        obtain ⟨p,hp,hq⟩ := he
        have h0 := single_le_sum hf hp
        rw [show f p e = m e.1 e.2 from if_pos hq] at h0
        exact h0
      · have hz : m e.1 e.2 = 0 := by simp [m,mass,pay,h]
        rw [hz]
        exact sum_nonneg hf
  refine ⟨n,?_⟩
  change 72/100 ≤ ∑ e ∈ A, m e.1 e.2
  linarith

end Runner
