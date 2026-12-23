import Orbit.Transport
import Orbit.Outer

noncomputable section
open Finset
namespace Runner

abbrev Ticket := ℕ × ℤ
def licensed (S : Finset ℕ) (i : Ticket) := i.1 ∈ S
def station (c : ℕ → ℝ) (i : Ticket) := node c i.1 i.2
def extent (k y : ℝ) (i : Ticket) := reach k i.1 y
def closest (c : ℕ → ℝ) (x : ℝ) (v : ℕ) : Ticket := (v,round (v*x-c v))
def active (k : ℝ) (S : Finset ℕ) (c : ℕ → ℝ) (y x : ℝ) :=
  (S.filter (fun v => distV k c v x ≤ 1/y)).image (closest c x)

variable {k h x e a b y : ℝ} {c : ℕ → ℝ} {S : Finset ℕ} {v w : ℕ} {i n : ℤ}

lemma within_reach (hk : 0 < k) (hv : 0 < v) (hy : 0 < y)
    (h : |x-node c v n| ≤ reach k v y) :
    distV k c v x ≤ 1/y := by
  refine le_trans (mul_le_mul_of_nonneg_left (wrap_le _ n) (by positivity : 0 ≤ 2*k)) ?_
  rw [node_dist hv,← mul_assoc]
  refine le_trans (mul_le_mul_of_nonneg_left h (by positivity)) ?_
  unfold reach rad
  field_simp
  exact le_rfl

lemma standing (hk : 0 < k) (hS : PosSet S) (hy : 1/k < y) (x : ℝ) (c : ℕ → ℝ) :
    Line.AtPoint (active k S c y x) (licensed S) (station c) (extent k y) x := by
  have hy' : 0 < y := lt_trans (by positivity) hy
  rintro ⟨v,n⟩
  simp only [active,mem_image,mem_filter,closest,Prod.mk.injEq,
    licensed,station,extent]
  constructor
  · rintro ⟨w,⟨hw,h⟩,rfl,rfl⟩
    exact ⟨hw,node_at hk (hS w hw) hy' h⟩
  rintro ⟨hv,hn⟩
  have hp := hS v hv
  have h := within_reach hk hp hy' hn
  have hc := reach_small hk hp hy
  exact ⟨v,⟨hv,h⟩,rfl,node_same hp ((node_at hk hp hy' h).trans_lt hc) (hn.trans_lt hc)⟩

lemma has_active (hx : x ∉ good k S c (1/y)) : (active k S c y x).Nonempty := by
  simp only [good,Set.mem_setOf_eq] at hx
  push_neg at hx
  obtain ⟨v,hv,h⟩ := hx
  exact ⟨_,mem_image_of_mem _ (mem_filter.mpr ⟨hv,h⟩)⟩

lemma at_edge (hk : 0 < k) (hv : 0 < v) (hy : 1/k < y)
    (h : |x-node c v n| = reach k v y) : distV k c v x = 1/y := by
  have hy' : 0 < y := lt_trans (by positivity) hy
  rw [distV,node_short hv (h.trans_lt (reach_small hk hv hy)),h,reach,rad]
  field_simp

lemma peg_own (hk : 0 < k) (hS : PosSet S) (hy : 1/k < y) (hv : v ∈ S)
    (he : |e| = 1)
    (h : Line.OutRight (licensed S) (fun j => e*station c j) (extent k y) (v,n)) :
    peg k c v n e y ∈ own k S c v := by
  have hy' : 0 < y := lt_trans (by positivity) hy
  have hp := hS v hv
  let x := peg k c v n e y
  have hx : e*x = e*node c v n + reach k v y := by
    have he2 : e*e = 1 := by rw [← sq,← sq_abs,he,one_pow]
    dsimp [x,peg]
    rw [mul_add,← mul_assoc,he2,one_mul]
  intro w hw
  rw [peg_dist hk hp hy he]
  change 1/y ≤ distV k c w x ∧ _
  rcases lt_or_ge (1/y) (distV k c w x) with hlt|hle
  · exact ⟨hlt.le,fun _ => hlt⟩
  have hw' := hS w hw
  let m := round (w*x-c w)
  have hg : |e*node c v n + reach k v y - e*node c w m| = |x-node c w m| := by
    rw [← hx,← mul_sub,abs_mul,he,one_mul]
  obtain ⟨g1,g2⟩ := abs_le.mp (hg.trans_le (node_at hk hw' hy' hle))
  have h' := h (w,m) hw
  change e*node c w m - reach k w y ≤ e*node c v n + reach k v y →
    e*node c v n + reach k v y ≤ e*node c w m + reach k w y →
      e*node c w m + reach k w y = e*node c v n + reach k v y ∧
      reach k w y ≤ reach k v y at h'
  obtain ⟨eq,le⟩ := h' (by linarith) (by linarith)
  have hd : |x-node c w m| = reach k w y := by
    rw [← hg,← eq,add_sub_cancel_left,abs_of_pos (reach_pos hk hw' hy')]
  exact ⟨(at_edge hk hw' hy hd).ge,fun hlt => False.elim
    ((reach_anti hk hw' hlt hy').not_ge le)⟩

lemma diff_meet (hk : 0 < k) (hv : 0 < v) (hy : 1/k < y)
    (h : Line.Meet (station c) (extent k y) x (v,n) (w,i)) : v ≠ w := by
  rintro rfl
  obtain ⟨-,-,l,s,t⟩ := h
  simp only [station,extent] at l s t
  have g := reach_small hk hv hy
  have hp := reach_pos hk hv (lt_trans (by positivity) hy)
  have hn : n = i := node_same (x:=node c v n+reach k v y) hv
    (abs_lt.mpr ⟨by linarith,by linarith⟩) (abs_lt.mpr ⟨by linarith,by linarith⟩)
  subst i
  exact lt_irrefl _ l

end Runner
