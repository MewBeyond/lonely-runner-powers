import Orbit.Extraction

noncomputable section
open Finset
namespace Runner

abbrev Links := Finset (ℕ × ℕ)
def rev (R : Links) := R.image Prod.swap
def hood (R : Links) (i : ℕ) := (R.filter (fun e => e.1 = i)).image Prod.snd
def degree (R : Links) (i : ℕ) : ℝ := (hood R i).card
def co (u v : ℕ) : ℝ := red u v

variable {R E : Links} {S T : Finset ℕ} {x y : ℕ → ℝ} {i j f g : ℕ}

@[simp] lemma mem_rev {e : ℕ × ℕ} : e ∈ rev R ↔ e.swap ∈ R := by
  simp [rev,mem_image,Prod.swap_eq_iff_eq_swap]
@[simp] lemma rev_rev (R : Links) : rev (rev R) = R := by ext; simp
lemma rev_sub (h : R ⊆ S ×ˢ T) : rev R ⊆ T ×ˢ S := by
  rintro ⟨i,j⟩ hi
  have he := mem_product.mp (h (mem_rev.mp hi))
  exact mem_product.mpr ⟨he.2,he.1⟩
lemma sum_rev (R : Links) (f : ℕ × ℕ → ℝ) :
    ∑ e ∈ rev R, f e = ∑ e ∈ R, f e.swap :=
  sum_image (Prod.swap_injective.injOn)

@[simp] lemma mem_hood : j ∈ hood R i ↔ (i,j) ∈ R := by simp [hood]
lemma hood_sub (h : R ⊆ S ×ˢ T) (i : ℕ) : hood R i ⊆ T :=
  fun _ hj => (mem_product.mp (h (mem_hood.mp hj))).2

lemma co_ge (hi : 0 < i) (j : ℕ) : 1 ≤ co i j := by
  unfold co
  exact_mod_cast red_pos hi j
lemma co_pos (hi : 0 < i) (j : ℕ) : 0 < co i j := zero_lt_one.trans_le (co_ge hi j)
lemma thickness_eq (f g : ℕ) : thickness f g = co f g * co g f := rfl
lemma thickness_ge (hf : 0 < f) (hg : 0 < g) : 1 ≤ thickness f g :=
  one_le_mul_of_one_le_of_one_le (co_ge hf g) (co_ge hg f)

lemma thick_swap (i j : ℕ) : thickness i j = thickness j i := mul_comm _ _

lemma deg_pos (h : (i,j) ∈ R) : 0 < degree R i := by
  unfold degree
  exact_mod_cast card_pos.mpr (show (hood R i).Nonempty from ⟨_,mem_hood.mpr h⟩)

lemma row_sum_links (h : R ⊆ S ×ˢ T) (a : ℕ → ℕ → ℝ) :
    ∑ e ∈ R, a e.1 e.2 = ∑ i ∈ S, ∑ j ∈ hood R i, a i j := by
  rw [← sum_fiberwise_of_maps_to (s:=R) (t:=S) (g:=Prod.fst)
    (fun e he => (mem_product.mp (h he)).1)]
  apply sum_congr rfl
  intro i _
  apply sum_bij (fun e _ => e.2)
  · rintro ⟨u,v⟩ he
    obtain ⟨he,r⟩ := mem_filter.mp he
    dsimp at r
    subst u
    exact mem_hood.mpr he
  · intro e he e' he' h'
    exact Prod.ext ((mem_filter.mp he).2.trans (mem_filter.mp he').2.symm) h'
  · intro j hj
    exact ⟨(i,j),mem_filter.mpr ⟨mem_hood.mp hj,rfl⟩,rfl⟩
  intro e he
  simp only [(mem_filter.mp he).2]

lemma row_sum_bound (h : R ⊆ S ×ˢ T) (hx : x ∈ simplex S) {a : ℕ → ℕ → ℝ} {L : ℝ}
    (hc : ∀ i ∈ S, ∑ j ∈ hood R i, a i j ≤ L) :
    ∑ e ∈ R, x e.1 * a e.1 e.2 ≤ L := by
  rw [row_sum_links h (fun i j => x i * a i j)]
  simp only [← mul_sum]
  exact (sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hc i hi)
    (prob_nn hx i))).trans_eq (by rw [← sum_mul,prob_sum hx,one_mul])

end Runner
