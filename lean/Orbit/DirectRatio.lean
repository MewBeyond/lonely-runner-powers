import Orbit.Funding

noncomputable section
open Finset
namespace Runner
namespace Sectors

variable {S I : Finset ℕ} {v w z h j : ℕ}

lemma thick_numerator (H : ValGap h S) (hs : PosSet S) (hv : v ∈ S) (hw : w ∈ S)
    (hz : z ∈ S) : Thick h (red z (v.gcd w)) := by
  have hp := hs v hv
  have hq := hs w hw
  have hr := hs z hz
  refine ⟨red_pos hr _,?_⟩
  intro p
  have he : ord p (v.gcd w) = min (ord p v) (ord p w) := by
    rw [ord,Nat.factorization_gcd hp.ne' hq.ne',Finsupp.inf_apply];rfl
  rw [ord_red hr (Nat.gcd_pos_of_pos_left _ hp),he]
  rcases min_choice (ord p v) (ord p w) with e|e
  · have := H.sep hv hz p
    omega
  have := H.sep hw hz p
  omega

lemma direct_ratio (hv : 0 < v) (hz : 0 < z) (W : Witness h j v w z)
    (hb : red z (v.gcd w) ≤ 2*(2^j)^2) :
    red z (v.gcd w) * red (v.gcd w) z ≤ 2^(3*j+1) ∧
      Funded h (1+3*j-discount h j) (red z (v.gcd w)) (red (v.gcd w) z) := by
  obtain ⟨C,_,hc,_,ec,-⟩ := W.parts hv hz
  have h := W.credit
  have hg := W.right
  rw [ec] at h hg
  exact ⟨short_product hb ((Nat.le_mul_of_pos_right _ hc).trans hg),
    direct_fund hb hc (red_pos (Nat.gcd_pos_of_pos_left _ hv) _) hg h⟩

lemma direct_count (e : Level h j) (H : ValGap h S) (hs : PosSet S)
    (hv : 0 < v) (sub : I ⊆ S)
    (hw : ∀ z ∈ I, Nonempty (Witness h j v w z))
    (hb : ∀ z ∈ I, red z (v.gcd w) ≤ 2*(2^j)^2) :
    (I.card:ℝ) ≤ columns h j (1+3*j-discount h j) := by
  have hr (z) (hz : z ∈ I) :=
    direct_ratio hv (hs _ (sub hz)) (hw _ hz).some (hb _ hz)
  exact limit e (H.sub sub) (hs.sub sub) (Nat.gcd_pos_of_pos_left _ hv)
    (fun _ g => (hr _ g).1) (fun _ g => (hr _ g).2)

end Sectors
end Runner
