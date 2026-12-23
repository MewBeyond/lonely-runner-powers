import Orbit.PrimitivePositions
import Orbit.Fees

noncomputable section
open Finset
namespace Runner
namespace Trio

def LargeLines (S : Finset ℕ) (J : ℕ) (σ : ℝ) :=
  ∀ j : ℕ, J≤j → ((positions S j).card:ℝ) ≤ (S.card:ℝ)^2 * bp ((1-σ)*j)
def SmallLines (S : Finset ℕ) (J κ : ℕ) (t : ℝ) :=
  ∃ a b : ℝ, 2 ≤ a ∧ 2+κ+t+b+(a-1)*J ≤ 3*t-100 ∧
    ∀ j < J, ((positions S j).card:ℝ) ≤ bp (b+a*j)

variable {S : Finset ℕ} {J κ K k : ℕ} {t σ : ℝ}

lemma small_total (h : SmallLines S J κ t) :
    ∑ u ∈ project S, lineBill S t κ (range J) u ≤ bp (3*t-100) := by
  obtain ⟨a,b,ha,hb,hs⟩ := h
  refine (charge_total (project S) (linePrice t κ)
    (m:=fun j => b+a*j) (fun j hj => hs j (mem_range.mp hj))).trans ?_
  refine le_trans ?_ ((growing (show 1 ≤ a-1 by linarith) (2+κ+t+b) J).trans (bp_mono hb))
  refine sum_le_sum fun i _ => ?_
  exact le_of_eq (by unfold linePrice;congr 1;ring)

lemma large_total (h : LargeLines S J σ) (ht : (S.card:ℝ)=bp t)
    (hs : 1/256≤σ) (hu : σ≤1) (hk : 112+κ ≤ σ*J) (K : ℕ) :
    ∑ u ∈ project S, lineBill S t κ (upperRange J K) u ≤ bp (3*t-100) := by
  have h0 : 0 < σ := by linarith
  have hr (i) (hi : i ∈ upperRange J K) : J ≤ i := (mem_filter.mp hi).2
  have he (i) (hi : i ∈ upperRange J K) :
      ((positions S i).card:ℝ) ≤ bp (2*t+(1-σ)*i) := by
    refine (h i (hr _ hi)).trans_eq ?_
    rw [ht,bp_pow,← bp_add]
    push_cast
    congr 1
    ring
  refine (charge_total (project S) (linePrice t κ) he).trans ?_
  refine le_trans (b:=∑ i ∈ upperRange J K, bp (2+κ+3*t-σ*i)) ?_ ?_
  · exact sum_le_sum fun _ _ => le_of_eq (by unfold linePrice;congr 1;ring)
  refine (declining_from h0 hu _ hr).trans ?_
  have h1 : 4/σ ≤ bp 10 := by
    rw [div_le_iff₀ h0,show bp 10 = 1024 by norm_num [bp]];linarith
  refine (mul_le_mul_of_nonneg_right h1 (bp_nn _)).trans ?_
  rw [← bp_add,bp_le];linarith

lemma relations_product (S : Finset ℕ) (R : ℝ) (K : ℕ) :
    relations S R K = ∑ u ∈ project S, cost₃ R K u.1 u.2.1 u.2.2 := by
  simp only [project,relations,sum_product]

theorem few_relations (hs : PosSet S) (hn : S.card = k) (ht : 500000≤bits k)
    (hk : 180*(κ:ℝ)≤bits k) (height : SparseHeights S (bits k))
    (small : SmallLines S J κ (bits k)) (large : LargeLines S J σ)
    (hl : 1/256≤σ) (hu : σ≤1) (hj : 112+κ ≤ σ*J) :
    FewRows S (middleHeight k) (freqLimit κ k) k := by
  have hp : 0 < k := by
    by_contra! e
    have : k=0 := by omega
    rw [this] at ht
    norm_num [bits] at ht
  have he : (k:ℝ)=bp (bits k) := (bp_bits (by positivity : (0:ℝ)<k)).symm
  let K := freqLimit κ k
  have hg : (K:ℝ)=bp (κ+bits k) := by
    unfold K freqLimit
    rw [bp_add,← he,← bp_cast,Nat.cast_mul]
  have hf := sum_le_sum (s:=project S) fun _ hx =>
    triple_budget hs hx (show 0 ≤ bits k by linarith) hg J
  rw [sum_add_distrib,sum_add_distrib] at hf
  unfold FewRows middleHeight
  rw [relations_product]
  refine hf.trans ((add_le_add (lattice_total height ht hk)
    (add_le_add (small_total small) (large_total large (by rw [hn];exact he) hl hu hj K))).trans ?_)
  rw [bp_sub,show (k:ℝ)^3 = bp (3*bits k) by
    conv_lhs => rw [he,bp_pow]
    push_cast;congr 1;ring]
  have := bp_nn (3*bits k)
  rw [show bp 100 = (2:ℝ)^100 by norm_num [bp]]
  linarith

end Trio
end Runner
