import Orbit.Band

noncomputable section
open Finset
namespace Runner

def rad (k : ℝ) (v : ℕ) := 1/(2*k*v)
def node (c : ℕ → ℝ) (v : ℕ) (n : ℤ) := ((n:ℝ)+c v)/v
def cap (h : ℝ) (v : ℕ) := min 1 (h*v)
def reach (k : ℝ) (v : ℕ) (y : ℝ) := rad k v / y
def halfCell (v : ℕ) := 1/(2*(v:ℝ))
def inner (k h : ℝ) (v : ℕ) (y : ℝ) := reach k v y * (1-cap h v)
def peg (k : ℝ) (c : ℕ → ℝ) (v : ℕ) (n : ℤ) (e y : ℝ) :=
  node c v n + e * reach k v y

variable {k h x e a b y : ℝ} {c : ℕ → ℝ} {v w : ℕ} {i n : ℤ}

lemma rad_pos (hk : 0 < k) (hv : 0 < v) : 0 < rad k v := by unfold rad;positivity
lemma cell_pos (hv : 0 < v) : 0 < halfCell v := by unfold halfCell;positivity
lemma cap_pos (hh : 0 < h) (hv : 0 < v) : 0 < cap h v := by unfold cap;positivity
lemma cap_le (h : ℝ) (v : ℕ) : cap h v ≤ 1 := min_le_left ..
lemma cap_le' (h : ℝ) (v : ℕ) : cap h v ≤ h*v := min_le_right ..
lemma cap_eq (h : ℝ) (v : ℕ) (hc : cap h v < 1) : cap h v = h*v :=
  min_eq_right (le_of_not_ge fun ha => hc.ne (min_eq_left ha))

lemma reach_pos (hk : 0 < k) (hv : 0 < v) (hy : 0 < y) :
    0 < reach k v y := div_pos (rad_pos hk hv) hy

lemma reach_small (hk : 0 < k) (hv : 0 < v) (hy : 1/k < y) :
    reach k v y < halfCell v := by
  have hy' : 0 < y := lt_trans (by positivity) hy
  rw [reach,rad,halfCell, div_div, one_div_lt_one_div (by positivity) (by positivity)]
  calc
    _ = 2*k*v*(1/k) := by field_simp
    _ < _ := by gcongr

lemma reach_anti (hk : 0 < k) (hv : 0 < v) (hw : v < w) (hy : 0 < y) :
    reach k w y < reach k v y := by unfold reach rad;gcongr

lemma inner_nn (hk : 0 < k) (hv : 0 < v) (hy : 0 < y) (h : ℝ) :
    0 ≤ inner k h v y :=
  mul_nonneg (reach_pos hk hv hy).le (sub_nonneg.mpr (cap_le h v))

lemma inner_lt (hk : 0 < k) (hv : 0 < v) (hy : 0 < y) (hh : 0 < h) :
    inner k h v y < reach k v y :=
  mul_lt_of_lt_one_right (reach_pos hk hv hy) (sub_lt_self _ (cap_pos hh hv))

lemma node_eq (hv : 0 < v) (c : ℕ → ℝ) (n : ℤ) : v*node c v n - c v = n := by
  unfold node
  field_simp
  ring

lemma node_shift (hv : 0 < v) (c : ℕ → ℝ) (n i : ℤ) :
    node c v (n+v*i) = node c v n + i := by
  unfold node
  push_cast
  field_simp
  ring

lemma node_same (hv : 0 < v) (hi : |x-node c v i| < halfCell v)
    (hn : |x-node c v n| < halfCell v) : i = n := by
  have h : |(i:ℝ) - n| < 1 := by
    rw [← node_eq hv c i,← node_eq hv c n,sub_sub_sub_cancel_right,← mul_sub,
      abs_mul,abs_of_pos (Nat.cast_pos.mpr hv)]
    have h1 : |node c v i-node c v n| < halfCell v + halfCell v := by
      rw [abs_sub_comm x] at hi
      exact (abs_sub_le _ x _).trans_lt (add_lt_add hi hn)
    refine lt_of_lt_of_eq (mul_lt_mul_of_pos_left h1 (Nat.cast_pos.mpr hv)) ?_
    unfold halfCell
    field_simp
    ring
  have h2 : |i-n| < 1 := by exact_mod_cast h
  obtain ⟨_,_⟩ := abs_lt.mp h2
  omega

lemma normalize_node (hv : 0 < v) (n : ℤ) :
    ∃ j ∈ range v, ∃ i : ℤ, n = j+v*i := by
  have h : (0:ℤ) < v := by exact_mod_cast hv
  have h0 := Int.emod_nonneg n h.ne'
  refine ⟨(n%v).toNat,mem_range.mpr ?_,n/v,?_⟩
  · have g := Int.emod_lt_of_pos n h
    omega
  rw [Int.toNat_of_nonneg h0,Int.emod_add_mul_ediv]

lemma node_dist (hv : 0 < v) (x : ℝ) (c : ℕ → ℝ) (n : ℤ) :
    |v*x-c v-n| = v * |x-node c v n| := by
  conv => rhs; lhs; rw [← abs_of_pos (Nat.cast_pos.mpr hv : (0:ℝ)<v)]
  rw [← abs_mul]
  congr 1
  linarith [node_eq hv c n]

lemma node_short (hv : 0 < v) (h : |x-node c v n| < halfCell v) :
    wrap (v*x-c v) = v*|x-node c v n| := by
  rw [← node_dist hv,wrap_at]
  rw [node_dist hv]
  refine lt_of_lt_of_eq (mul_lt_mul_of_pos_left h (Nat.cast_pos.mpr hv)) ?_
  unfold halfCell
  field_simp

lemma node_at (hk : 0 < k) (hv : 0 < v) (hy : 0 < y)
    (h : distV k c v x ≤ 1/y) :
    |x-node c v (round (v*x-c v))| ≤ reach k v y := by
  rw [distV,wrap,node_dist hv] at h
  unfold reach rad
  field_simp at h ⊢
  linarith

lemma peg_dist (hk : 0 < k) (hv : 0 < v) (hy : 1/k < y) (he : |e| = 1)
    (c : ℕ → ℝ) (n : ℤ) :
    distV k c v (peg k c v n e y) = 1/y := by
  have hy' : 0 < y := lt_trans (by positivity) hy
  have h : |peg k c v n e y - node c v n| = reach k v y := by
    rw [peg,add_sub_cancel_left,abs_mul,he,one_mul,abs_of_pos (reach_pos hk hv hy')]
  rw [distV,node_short hv (h.trans_lt (reach_small hk hv hy)),h,reach,rad]
  field_simp

end Runner
