import Orbit.TailBound

noncomputable section
open Finset
namespace Runner

def vgap (i j : ℕ) := i - j + (j - i)

lemma vgap_comm (i j : ℕ) : vgap i j = vgap j i := Nat.add_comm _ _
@[simp] lemma vgap_self (i : ℕ) : vgap i i = 0 := by simp [vgap]

variable {a b : Finset ℕ} {r : ℝ} {x y : ℕ → ℝ}

lemma geo_on (hr : 0 ≤ r) (hr' : r < 1) {f : ℕ → ℕ}
    (hf : Set.InjOn f a) : ∑ i ∈ a, r ^ (f i) ≤ (1-r)⁻¹ := by
  rw [← sum_image hf (f:=fun i => r^i)]
  have hs := hasSum_geometric_of_lt_one hr hr'
  exact (hs.summable.sum_le_tsum _ (fun i _ => pow_nonneg hr i)).trans_eq hs.tsum_eq

lemma side_geom (b : Finset ℕ) (i : ℕ) (hr : 0 ≤ r) (hr' : r < 1) :
    ∑ j ∈ b, r ^ vgap i j ≤ (1+r)/(1-r) := by
  have hl : (∑ j ∈ b with j < i, r ^ vgap i j) ≤ r * (1-r)⁻¹ := by
    have hin : Set.InjOn (fun j => i-j-1) (↑(b.filter (· < i)) : Set ℕ) := by
      intro x hx y hy
      simp only [mem_coe,mem_filter] at hx hy
      dsimp only
      omega
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (geo_on hr hr' hin) hr)
    rw [mul_sum]
    refine sum_le_sum fun j hj => le_of_eq ?_
    have h := (mem_filter.mp hj).2
    rw [show vgap i j = 1+(i-j-1) by unfold vgap; omega, pow_add, pow_one]
  have hg : (∑ j ∈ b with ¬j < i, r ^ vgap i j) ≤ (1-r)⁻¹ := by
    refine geo_on hr hr' ?_
    intro x hx y hy
    simp only [mem_coe,mem_filter] at hx hy
    unfold vgap
    omega
  rw [← sum_filter_add_sum_filter_not b (· < i)]
  refine (add_le_add hl hg).trans_eq ?_
  rw [div_eq_mul_inv]
  ring

def crossing (b r : ℝ) : ℝ := (b*r)^4 * (1-r^4)⁻¹ ^ 2

lemma crossing_nn (b r : ℝ) : 0 ≤ crossing b r := by
  unfold crossing
  positivity

lemma cross_bound {B : ℝ} (hB : 0 ≤ B) (hr : 0 ≤ r) (hr' : r < 1)
    (hx : ∀ i ∈ a, 0 ≤ x i) (hy : ∀ i ∈ b, 0 ≤ y i)
    {f g : ℕ → ℕ} (hf : Set.InjOn f a) (hg : Set.InjOn g b)
    (e : ∀ i ∈ a, ∀ j ∈ b, vgap i j = 1 + f i + g j) :
    ∑ i ∈ a, ∑ j ∈ b, B * r ^ vgap i j * wt (x i) * wt (y j) ≤
      rad4 (crossing B r) * (wt (∑ i ∈ a, x i) * wt (∑ j ∈ b, y j)) := by
  let u := fun i => wt (x i) * r ^ f i
  let v := fun j => wt (y j) * r ^ g j
  have he : (∑ i ∈ a, ∑ j ∈ b, B * r ^ vgap i j * wt (x i) * wt (y j)) =
      B*r * (∑ i ∈ a, u i) * ∑ j ∈ b, v j := by
    rw [mul_sum a u, sum_mul]
    refine sum_congr rfl fun i hi => ?_
    rw [mul_sum]
    apply sum_congr rfl
    intro j hj
    rw [e i hi j hj,pow_add,pow_add,pow_one]
    unfold u v
    ring
  rw [he]
  have hs {t : Finset ℕ} {z : ℕ → ℝ} {k : ℕ → ℕ}
      (hz : ∀ i ∈ t, 0 ≤ z i) (hk : Set.InjOn k t) :
      (∑ i ∈ t, wt (z i) * r ^ k i)^4 ≤
        (∑ i ∈ t, z i)^3 * (1-r^4)⁻¹ := by
    refine (wt_schwarz hz (y:=fun i => r^k i) (fun _ _ => by positivity)).trans ?_
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg (sum_nonneg hz) _)
    refine le_trans (le_of_eq ?_) (geo_on (pow_nonneg hr 4)
      (pow_lt_one₀ hr hr' (by decide : (4:ℕ) ≠ 0)) hk)
    exact sum_congr rfl fun i _ => by simp only [← pow_mul,Nat.mul_comm (k i) 4]
  have hz := crossing_nn B r
  have xn := sum_nonneg hx
  have yn := sum_nonneg hy
  apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0)
    (mul_nonneg (rad4_nn hz) (mul_nonneg (wt_nonneg xn) (wt_nonneg yn)))
  rw [mul_pow, mul_pow,mul_pow,mul_pow,rad4_four hz,mul_pow,wt_four xn,wt_four yn]
  have h1 := mul_le_mul_of_nonneg_left (hs hx hf) (mul_nonneg (pow_nonneg hB 4) (pow_nonneg hr 4))
  have h2 := mul_le_mul h1 (hs hy hg) (by positivity) (mul_nonneg (mul_nonneg (pow_nonneg hB _) (pow_nonneg hr _))
      (mul_nonneg (pow_nonneg xn _) (inv_nonneg.mpr (sub_nonneg.mpr
        (pow_lt_one₀ hr hr' (by decide : (4:ℕ) ≠ 0)).le))))
  refine h2.trans_eq ?_
  unfold crossing
  ring

end Runner
