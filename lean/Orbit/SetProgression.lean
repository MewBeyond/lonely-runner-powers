import Orbit.BohrBudget

noncomputable section
open Finset
namespace Runner
namespace Graphs
open scoped Pointwise

variable {S : Finset ℤ} {m J b : ℕ}

lemma len_ge (m : ℕ) : 2 ≤ length m :=
  le_self_pow₀ (by norm_num) (by rw [lengthIndex];omega)

lemma Controlled.generate (hs : Controlled S (bp m)) (hm : 38 ≤ m)
    (hk : bp (26*(m:ℝ)) ≤ m+bits (4*S.card)) :
    ∃ b : ℕ, 0 < b ∧ ∀ i < length m, (i:ℤ)*b ∈ diffs S 2 2 := by
  let n := 4*(diffs S 6 6).card
  have hn : 4*S.card ≤ n := Nat.mul_le_mul_left _ (big_diff hs.1)
  have ht : 0 < S.card := card_pos.mpr hs.1
  have hnn : 0 < n := lt_of_lt_of_le (by positivity) hn
  haveI : NeZero n := ⟨hnn.ne'⟩
  obtain ⟨r,B,hb⟩ := model_exists (n:=n) hs.1 rfl
  have h : B.Nonempty := card_pos.mp (by have := hb.wide;omega)
  have hn' : (n:ℝ) ≤ 24*bp m ^12*B.card := by
    have h1 : (S.card:ℝ) ≤ 6*(B.card:ℝ) := by exact_mod_cast hb.wide
    have h2 := mul_le_mul_of_nonneg_left h1 (pow_nonneg (bp_nn m) 12)
    have h3 : ((diffs S 6 6).card:ℝ) ≤ bp m ^12*S.card := hs.growth 6 6
    unfold n
    push_cast;linarith only [h2,h3]
  have h₄ : bp (26*(m:ℝ)) ≤ m+bits n :=
    hk.trans (add_le_add_left (bits_mono (by positivity) (by exact_mod_cast hn)) _)
  obtain ⟨d,hd,hf⟩ := bohr h (by linarith only [len_ge m] : 0 < length m)
    (bohr_budget hm h hn' h₄)
  exact hb.oriented (len_ge m) hd hf

def inAP (S : Finset ℤ) (J b : ℕ) (d : ℤ) :=
  (range J).filter fun i : ℕ => d+(i:ℤ)*b ∈ S

lemma progressions (hs : S.Nonempty) (h : ∀ i < J, (i:ℤ)*b ∈ diffs S 2 2) :
    ∃ d : ℤ, S.card*J ≤ (diffs S 3 2).card * (inAP S J b d).card := by
  have hn : (diffs S 3 2).Nonempty := (hs.nsmul).sub (hs.nsmul)
  let f := fun z : ℤ × ℕ => z.1 - (z.2:ℤ)*b
  have hf (z : ℤ × ℕ) (hz : z ∈ S ×ˢ range J) : f z ∈ diffs S 3 2 := by
    obtain ⟨hx,hi⟩ := mem_product.mp hz
    obtain ⟨u,hu,v,hv,e⟩ := mem_sub.mp (h z.2 (mem_range.mp hi))
    have he : More S 3 = S + More S 2 := by
      rw [More,show 3=1+(2:ℕ) from rfl,add_smul,one_smul];rfl
    unfold f
    rw [← e,diffs,he]
    exact mem_sub.mpr ⟨_,mem_add.mpr ⟨_,hx,_,hv,rfl⟩,_,hu,by ring⟩
  obtain ⟨d,_,T,hT,hh,he⟩ := large_fibre (S ×ˢ range J) _ f hn hf
  rw [card_product,card_range] at hh
  refine ⟨d,hh.trans (Nat.mul_le_mul_left _ (card_le_card_of_injOn Prod.snd ?_ ?_))⟩
  · intro z hz
    have g := he z hz
    obtain ⟨hx,hi⟩ := mem_product.mp (hT hz)
    exact mem_filter.mpr ⟨hi,by rw [← g];unfold f;simpa⟩
  intro x hx y hy hg
  refine Prod.ext ?_ hg
  have e := (he x hx).trans (he y hy).symm
  unfold f at e;rw [hg] at e
  exact sub_left_inj.mp e

end Graphs
end Runner
