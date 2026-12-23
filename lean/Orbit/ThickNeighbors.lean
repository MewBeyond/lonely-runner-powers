import Orbit.DenseEdge

noncomputable section
open Finset
namespace Runner

/-- A family of rational multiples of a fixed integer. -/
structure Packet (k C b : ℝ) (S : Finset ℕ) (f : ℕ) (U V : ℝ) (T : Finset ℕ) : Prop where
  center : 0 < f
  sub : T ⊆ S
  size : b*k ≤ T.card
  up : 0 < U
  vp : 0 < V
  area : U*V ≤ C*k
  sides : ∀ v ∈ T, co v f ≤ U ∧ co f v ≤ V

def DensePacket (k C b : ℝ) (S : Finset ℕ) := ∃ f U V T, Packet k C b S f U V T

variable {R : Links} {S : Finset ℕ} {i j f g : ℕ} {k C b c Z e : ℝ}

lemma Located.flip (H : Located R f g) : Located (rev R) g f where
  fp := H.gp
  gp := H.fp
  first := by
    rintro ⟨i,j⟩ h
    exact H.second _ (mem_rev.mp h)
  second := by
    rintro ⟨i,j⟩ h
    exact H.first _ (mem_rev.mp h)

lemma Located.factor (H : Located R f g) (h : (i,j) ∈ R) :
    thickness i j = thickness f g * (thickness i f * thickness j g) := by
  have h1 : red i j = red f g * (red i f * red g j) := H.first _ h
  have h2 : red j i = red g f * (red j g * red f i) := H.second _ h
  unfold thickness
  rw [h1,h2]
  push_cast
  ring

lemma vertex (H : Located R f g) (h : (i,j) ∈ R) (hs : PosSet S)
    (hR : R ⊆ S ×ˢ S) (hk : 0 < k) (hc : 0 < c)
    (hi : k*c < co i j) (hj : k*c < co j i) :
    k*c ≤ thickness f g * thickness i f ∨ k*c ≤ thickness g f * thickness j g := by
  rw [thick_swap g f]
  by_contra! h0
  obtain ⟨is,js⟩ := mem_product.mp (hR h)
  have hl := mul_lt_mul_of_pos_right hi (mul_pos hk hc)
  have hl' := mul_lt_mul_of_pos_left hj (co_pos (hs i is) j)
  have hg : (k*c)*(k*c) < thickness i j := hl.trans hl'
  have hf := thickness_pos H.fp H.gp
  have h1 := mul_lt_mul_of_pos_right h0.1
    (mul_pos hf (thickness_pos (hs j js) H.gp))
  have h2 := mul_lt_mul_of_pos_left h0.2 (mul_pos hk hc)
  have h3 := le_mul_of_one_le_left (thickness_pos (hs i is) (hs j js)).le
    (thickness_ge H.fp H.gp)
  rw [H.factor h] at hg h3
  linarith only [h1,h2,h3,hg]

lemma packet_of_edge (H : Located R f g) (hR : R ⊆ S ×ˢ S)
    (hs : PosSet S) (hi : i ∈ S) (hk : 0 < k) (hc : 0 < c) (hz : 0 < Z)
    (hb : b*k < degree R i) (ht : k*c ≤ thickness f g * thickness i f)
    (hr : inBox 1 (k*Z) (k*Z) R) :
    DensePacket k (Z^2/c) b S := by
  let U := k*Z / co g f / co f i
  let V := k*Z / co f g / co i f
  have hp := co_pos (hs i hi) f
  have hq := co_pos H.fp i
  have hg := co_pos H.gp f
  have hf := co_pos H.fp g
  refine ⟨g,U,V,hood R i,H.gp,hood_sub hR _,hb.le,by unfold U;positivity,
    by unfold V;positivity,?_,?_⟩
  · unfold U V
    rw [thickness_eq,thickness_eq i] at ht
    field_simp
    linarith only [ht]
  intro j hj
  obtain ⟨-,h1,-,h2⟩ := H.to_rect (Subset.refl R) hr i j (mem_hood.mp hj)
  exact ⟨(le_div_iff₀ hq).mpr (by rw [mul_comm];exact h2),
    (le_div_iff₀ hp).mpr (by rw [mul_comm];exact h1)⟩

def bundleFrac (Z e : ℝ) := keptLimit Z e / 5
def bundleFloor (Z e : ℝ) := (bundleFrac Z e)^4 / ((2^22)^4*Z)
def bundleArea (Z e : ℝ) := Z^2/bundleFloor Z e

lemma bundle_pos (hz : 0 < Z) (he : 0 < e) :
    0 < bundleFrac Z e ∧ 0 < bundleFloor Z e ∧ 0 < bundleArea Z e := by
  have := keptLimit_pos hz he
  unfold bundleArea bundleFloor bundleFrac
  constructor
  · positivity
  constructor <;> positivity

/-- Inverting the rectangular edge bound at any fixed positive density. -/
lemma dense_packet (hs : PosSet S) (hn : (S.card:ℝ) ≤ k) (hk : 0 < k)
    (hz : 0 < Z) (he : 0 < e) (hf : ¬Few k Z e S) :
    DensePacket k (bundleArea Z e) (bundleFrac Z e) S := by
  have hE := lowPairs_subset k Z S
  have hd : e*k^2 < (lowPairs k Z S).card := lt_of_not_ge hf
  have he' : 0 < ∑ p ∈ lowPairs k Z S, edgeWt false p := by
    simpa [edgeWt] using (show 0 < ((lowPairs k Z S).card:ℝ) from
      lt_trans (by positivity) hd)
  obtain ⟨R,f,g,x,y,H⟩ := extract hE hs hs he'
  have hb := lowPairs_box k Z S
  have hR := H.sub.trans hE
  have hr : inBox 1 (k*Z) (k*Z) R := fun _ h => hb _ (H.sub h)
  have hr' : inBox 1 (k*Z) (k*Z) (rev R) := by
    rintro ⟨i,j⟩ h
    obtain ⟨a,b,c,d⟩ := hr _ (mem_rev.mp h)
    exact ⟨c,d,a,b⟩
  obtain ⟨ha,hc,-⟩ := bundle_pos hz he
  have ht : (2^22:ℝ)^4 * (bundleFloor Z e * Z) ≤ (bundleFrac Z e)^4 := by
    unfold bundleFloor;field_simp;exact le_rfl
  have hd' := H.dense hs hE hn hk hz he hb hd.le
  obtain ⟨i,j,h,hi,hj,u,v⟩ := choose_edge hs hR hn hk hz ha hc ht hr
    (by unfold bundleFrac;linarith only [hd'])
  obtain ⟨is,js⟩ := mem_product.mp (hR h)
  rcases vertex H.toLocated h hs hR hk hc u v with g1|g2
  · exact packet_of_edge H.toLocated hR hs is hk hc hz hi g1 hr
  exact packet_of_edge H.toLocated.flip (rev_sub hR) hs js hk hc hz hj g2 hr'

end Runner
