import Orbit.ThinNorm

noncomputable section
open Finset
namespace Runner

def ninth (x : ℝ) := x^(1/9:ℝ)

lemma ninth_nn {x : ℝ} (hx : 0 ≤ x) : 0 ≤ ninth x := Real.rpow_nonneg hx _
lemma ninth_one {x : ℝ} (hx : 1 ≤ x) : 1 ≤ ninth x :=
  Real.one_le_rpow hx (by norm_num)
lemma ninth_pow {x : ℝ} (hx : 0 ≤ x) : ninth x ^ 9 = x := by
  unfold ninth
  rw [← Real.rpow_mul_natCast hx]
  norm_num

lemma gain_four {x : ℝ} (hx : 0 ≤ x) : gain x ^ 4 = ninth x ^ 8 := by
  unfold gain ninth
  rw [← Real.rpow_mul_natCast hx, ← Real.rpow_mul_natCast hx]
  norm_num

lemma gain_cancel {x : ℝ} (hx : 0 ≤ x) : gain x ^ 4 * ninth x = x := by
  rw [gain_four hx,← pow_succ,ninth_pow hx]

lemma ninth_interp {x y a c : ℝ} (hx : 1 ≤ x) (h : x ≤ y) (hc : 0 ≤ c)
    (h1 : 1+a ≤ c) (h2 : y^9+a ≤ c*y) :
    x^9+a ≤ c*x := by
  have hf : ConvexOn ℝ (Set.Ici (0:ℝ)) (fun z => z^9-c*z) :=
    (convexOn_pow 9).sub ((concaveOn_id (convex_Ici _)).smul hc)
  have hg := hf.le_max_of_mem_segment (x:=1) (y:=y) (z:=x) (Set.mem_Ici.mpr zero_le_one)
    (Set.mem_Ici.mpr (zero_le_one.trans (hx.trans h))) (by rw [segment_eq_Icc (hx.trans h)]; exact ⟨hx,h⟩)
  exact (show x^9+a ≤ c*x by
    rcases max_choice (1^9-c*1) (y^9-c*y) with g|g <;> rw [g] at hg <;> linarith)

lemma ninth_end {x K e z : ℝ} (hx : 1 ≤ x) (h : x ≤ K)
    (he : 0 ≤ e) (hz : 0 ≤ z) (hz' : 1 ≤ K*z^9) :
    gain x ^ 4 * (1 + e*(K/x)) ≤ max ((1+e)*K*z) (1+e*K) := by
  let c := max ((1+e)*K*z) (1+e*K)
  have x0 := zero_lt_one.trans_le hx
  have k0 := x0.trans_le h
  have q : 1 ≤ ninth K * z := by
    apply le_of_pow_le_pow_left₀ (by decide : (9:ℕ) ≠ 0)
      (mul_nonneg (ninth_nn k0.le) hz)
    rw [one_pow,mul_pow,ninth_pow k0.le]
    exact hz'
  have h1 : 1+e*K ≤ c := le_max_right ..
  have h2 : (ninth K)^9 + e*K ≤ c*ninth K := by
    rw [ninth_pow k0.le]
    have ht : (1+e)*K*z ≤ c := le_max_left ..
    have h3 := mul_le_mul_of_nonneg_right ht (ninth_nn k0.le)
    linarith only [h3,mul_le_mul_of_nonneg_left q (show 0 ≤ (1+e)*K by positivity)]
  have p := ninth_interp (ninth_one hx) (Real.rpow_le_rpow x0.le h (by norm_num : (0:ℝ) ≤ 1/9))
    (zero_le_one.trans (by linarith [mul_nonneg he k0.le] : (1:ℝ) ≤ c)) h1 h2
  rw [ninth_pow x0.le] at p
  apply le_of_mul_le_mul_right _ (zero_lt_one.trans_le (ninth_one hx))
  rw [mul_right_comm,gain_cancel x0.le]
  change x * _ ≤ c * _
  field_simp
  linarith only [p]

end Runner
