import Orbit.ShortPulse
import Orbit.WidthIneq

noncomputable section
open Finset
namespace Runner

def boxLimit (Z e : ℝ) := ((2^22)^4 * Z^2 / e^4)^9
def keptLimit (Z e : ℝ) := ((72/100)*e)^4 / ((2^20)^4 * boxLimit Z e)

variable {Z e k : ℝ} {S : Finset ℕ} {E R : Links} {f g : ℕ} {x y : ℕ → ℝ}

lemma boxLimit_pos (hz : 0 < Z) (he : 0 < e) : 0 < boxLimit Z e := by
  unfold boxLimit;positivity
lemma keptLimit_pos (hz : 0 < Z) (he : 0 < e) : 0 < keptLimit Z e := by
  unfold keptLimit;have := boxLimit_pos hz he;positivity

lemma lowPairs_subset (k Z : ℝ) (S : Finset ℕ) : lowPairs k Z S ⊆ S ×ˢ S := filter_subset ..

lemma lowPairs_box (k Z : ℝ) (S : Finset ℕ) :
    inBox 1 (k*Z) (k*Z) (lowPairs k Z S) := by
  intro ij hij
  have h := (mem_filter.mp hij).2
  simp only [high,Nat.cast_max,max_le_iff] at h
  simp only [sub_self,zero_mul,co]
  exact ⟨Nat.cast_nonneg _,h.1,Nat.cast_nonneg _,h.2⟩

lemma Extracted.thin_center (H : Extracted false E S S R f g x y)
    (hs : PosSet S) (hE : E ⊆ S ×ˢ S) (hn : (S.card:ℝ) ≤ k)
    (hk : 0 < k) (hz : 0 < Z) (he : 0 < e)
    (hb : inBox 1 (k*Z) (k*Z) E) (hd : e*k^2 ≤ E.card) :
    thickness f g ≤ boxLimit Z e := by
  have g0 := thickness_pos H.fp H.gp
  have h := H.rect_ineq hs hs hE hn hn (by positivity) (by positivity) hb
  have j := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hd 4)
    (ninth_nn g0.le)).trans h
  have q : ninth (thickness f g) ≤ (2^22)^4 * Z^2 / e^4 := by
    rw [le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_left _ (by positivity : 0 < k^8)
    linarith only [j]
  exact (ninth_pow g0.le).symm.trans_le (pow_le_pow_left₀ (ninth_nn g0.le) q 9)

lemma Extracted.dense (H : Extracted false E S S R f g x y)
    (hs : PosSet S) (hE : E ⊆ S ×ˢ S) (hn : (S.card:ℝ) ≤ k)
    (hk : 0 < k) (hz : 0 < Z) (he : 0 < e)
    (hb : inBox 1 (k*Z) (k*Z) E) (hd : e*k^2 ≤ E.card) :
    keptLimit Z e * k^2 ≤ R.card := by
  have ht := H.thin_center hs hE hn hk hz he hb hd
  have h0 := thickness_pos H.fp H.gp
  have hg : gain (thickness f g)^4 ≤ boxLimit Z e :=
    (le_mul_of_one_le_right (by positivity)
      (ninth_one (thickness_ge H.fp H.gp))).trans
        ((gain_cancel h0.le).trans_le ht)
  have hu := mul_le_mul hg (norm_four (H.sub.trans hE) H.xl H.yr)
    (by positivity) (boxLimit_pos hz he).le
  have hl := ((pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ) ≤ 72/100)) 4).trans
    (H.plain hn hn)).trans (mul_le_mul_of_nonneg_left hu (by positivity))
  have h1 := boxLimit_pos hz he
  unfold keptLimit
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < k^6)
  linarith only [hl]

end Runner
