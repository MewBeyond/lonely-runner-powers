import Orbit.Separation

noncomputable section
open Finset
namespace Runner

structure Budget (B r loss : ℝ) : Prop where
  bn : 0 ≤ B
  rn : 0 ≤ r
  rs : r < 1
  test : ∃ t : ℝ, 0 < t ∧ t ≤ 13/100 ∧ crossing B r < gateF (71/100) ∧
    crossing B r < gateF t ∧
    ∀ u : ℝ, 0 ≤ u → u ≤ t → gateF u ≤ crossing B r → u^3 ≤ loss

variable {I : Finset ℕ} {x y : ℕ → ℝ} {m : ℕ → ℕ → ℝ} {B r loss : ℝ}

lemma Grid.median (H : Grid I m x y) :
    ∃ n : ℕ, (∑ i ∈ I with i < n, (x i + y i)) ≤ 1 ∧
      (∑ i ∈ I with n < i, (x i + y i)) ≤ 1 := by
  let f := fun i => x i + y i
  have h : ∑ i ∈ I, f i = 2 := by unfold f; rw [sum_add_distrib,H.xs,H.ys]; norm_num
  have e : ∃ n : ℕ, 1 ≤ ∑ i ∈ I with i ≤ n, f i := by
    refine ⟨I.sup id, ?_⟩
    rw [sum_filter_of_ne (s:=I) (p:=fun i => i ≤ I.sup id) (fun i hi _ => le_sup (f:=id) hi), h]
    norm_num
  classical
  let n := Nat.find e
  refine ⟨n,?_,?_⟩
  · by_cases hn : n = 0
    · simp [hn]
    have q : ¬ 1 ≤ ∑ i ∈ I with i ≤ n-1, f i :=
      Nat.find_min e (show n-1 < n by omega)
    have eq : I.filter (· < n) = I.filter (· ≤ n-1) := by
      ext i; simp only [mem_filter]; apply and_congr_right; intro _; omega
    rw [eq]
    exact (lt_of_not_ge q).le
  have hl : 1 ≤ ∑ i ∈ I with i ≤ n, f i := Nat.find_spec e
  have ht := sum_filter_add_sum_filter_not I (· ≤ n) f
  have eq : I.filter (n < ·) = I.filter (fun i => ¬ i ≤ n) := by
    ext; simp only [mem_filter,not_le]
  rw [eq]
  change ∑ i ∈ I with ¬ i ≤ n, f i ≤ 1
  linarith

lemma Grid.side_loss (H : Grid I m x y) (h : Fine I m x y B r)
    (bu : Budget B r loss)
    (P : ℕ → Prop) [DecidablePred P]
    (hc : Separated (I.filter P) (I.filter fun i => ¬P i))
    (hw : ∑ i ∈ I with P i, (x i + y i) ≤ 1) :
    box (I.filter P) (I.filter P) m ≤ loss := by
  obtain ⟨t,ht,ht',hz,hz',hg⟩ := bu.test
  rcases le_total (∑ i ∈ I with P i, y i) (∑ i ∈ I with P i, x i) with hy|hx
  · obtain ⟨u,a,b,c,d⟩ := H.one_side h bu.bn bu.rn bu.rs P hc hw hy ht ht' hz hz'
    exact d.trans (hg u a b c)
  have hw' : (∑ i ∈ I with P i, (y i + x i)) ≤ 1 := by
    simpa only [add_comm] using hw
  obtain ⟨u,a,b,c,d⟩ := H.swap.one_side h.swap bu.bn bu.rn bu.rs P hc hw' hx ht ht' hz hz'
  rw [box_swap]
  exact d.trans (hg u a b c)

lemma Grid.choose_cut (H : Grid I m x y) (h : Fine I m x y B r)
    (bu : Budget B r loss) :
    ∃ n : ℕ, box (I.filter (· < n)) (I.filter (· < n)) m ≤ loss ∧
      box (I.filter (n < ·)) (I.filter (n < ·)) m ≤ loss := by
  obtain ⟨n,h1,h2⟩ := H.median
  refine ⟨n,H.side_loss h bu _ (split_at I n) h1, H.side_loss h bu _ ?_ h2⟩
  have h3 : (I.filter (n < ·)) = I.filter (fun i => ¬i < n+1) := by
    ext i; simp only [mem_filter]; apply and_congr_right; intro _; omega
  have h4 : (I.filter (fun i => ¬n < i)) = I.filter (· < n+1) := by
    ext i; simp only [mem_filter]; apply and_congr_right; intro _; omega
  rw [h3,h4]
  exact (split_at I (n+1)).swap

lemma Grid.global (H : Grid I m x y) {c : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (hc : 0 ≤ c)
    (hs : ∀ i ∈ I, ∀ j ∈ I, c*m i j ≤ r ^ vgap i j * wt (x i) * wt (y j)) :
    c^2 ≤ (1+r^2)/(1-r^2) := by
  refine le_trans ?_ (kernel_bound H.xs H.xn H.ys H.yn hr hr')
  apply pow_le_pow_left₀ hc
  have eq : ∑ i ∈ I, ∑ j ∈ I, c*m i j = c := by
    simp only [← mul_sum]
    rw [sum_congr rfl H.row,H.xs,mul_one]
  exact eq.symm.trans_le (sum_le_sum fun i hi => sum_le_sum (hs i hi))

end Runner
