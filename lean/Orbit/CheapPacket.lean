import Orbit.CorridorCost
import Orbit.ThickNeighbors

noncomputable section
open Finset
namespace Runner

variable {k C δ U V μ t : ℝ} {P S T : Finset ℕ} {c : ℕ → ℝ} {D L f v a b : ℕ}

lemma lane_of_hit (hk : 0 < k) (hD : 0 < D) (hv : 0 < V) (hb : 0 < b)
    (hu : (b:ℝ) ≤ V) (hd : b ∣ f) (hf : 0 < f) (hL : 0 < L)
    (ha : 0 < a) (he : a*f = b*v) (hμ : 0 ≤ μ)
    (hc : ∃ j : ℤ, (D:ℝ)*c v = j)
    (h : distV k c v (L*t) ≤ μ) :
    t ∈ lanes P (D*f*a*L) (D*μ/k) V := by
  obtain ⟨j,hj⟩ := hc
  let y : ℝ := v*(L*t)-c v
  let n := (b:ℤ) * (j+D*round y)
  have e : (a:ℝ)*f = b*v := by exact_mod_cast he
  refine mem_lanes (by positivity) (by positivity) hv.le hb hu
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd D) a) L)
    (show (b:ℤ) ∣ n from dvd_mul_right ..) ?_
  have eq : ((D*f*a*L:ℕ):ℝ)*t - n = (D:ℝ)*b*(y - round y) := by
    unfold n
    push_cast
    rw [← hj]
    unfold y
    linear_combination D*L*t*e
  rw [eq,abs_mul,abs_of_nonneg (show (0:ℝ) ≤ D*b by positivity)]
  have ht : |y-round y| ≤ μ/k := by
    rw [le_div_iff₀ hk]
    change 2*k*|y-round y| ≤ μ at h
    linarith
  apply le_trans (mul_le_mul_of_nonneg_left ht (by positivity))
  exact le_of_eq (by ring)

lemma packet_cheap (H : Packet k C δ S f U V T) (hs : PosSet S) (hk : 0 < k)
    (hD : 0 < D) (hc : Lattice D T c) (hμ : 0 ≤ μ)
    (hp : Primes P) (hj : 0 < invMass P) (hv : cycleLen P ≤ V) :
    area (hits k T c μ) ≤ 512*(D:ℝ)*μ*C/invMass P := by
  have hL := cycle_pos hp
  have hf := H.center
  rw [← hits_stretch k T c μ hL]
  let I := fun a => lanes P (D*f*a*cycleLen P) (D*μ/k) V
  let B := 512*(D*μ/k)*V/invMass P
  have h1 : ∀ a ∈ spans U, area (I a) ≤ B := by
    intro a ga
    have h := ((mem_spans H.up.le).mp ga).1
    exact lanes_cost hp hj (by positivity)
      (fun p gp => dvd_mul_of_dvd_right (cycle_dvd gp) _) (by positivity) hv
  refine le_trans (area_cover (f:=I) (b:=fun _ => B) ?_ h1) ?_
  · intro t ht
    obtain ⟨v,g,h⟩ := mem_hits.mp ht
    obtain ⟨hu,hw⟩ := H.sides v g
    have ha := red_pos (hs v (H.sub g)) f
    exact ⟨red v f,(mem_spans H.up.le).mpr ⟨ha,hu⟩,
      lane_of_hit hk hD H.vp (red_pos hf v) hw (red_dvd f v) hf hL ha
        (red_cross v f) hμ (hc v g) h⟩
  have h0 := H.vp
  rw [sum_const,nsmul_eq_mul]
  unfold B
  apply le_trans (mul_le_mul_of_nonneg_right (spans_card H.up.le) (by positivity))
  field_simp
  have h2 := mul_le_mul_of_nonneg_left H.area hμ
  linarith only [h2]

end Runner
