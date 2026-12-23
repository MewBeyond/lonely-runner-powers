import Orbit.InvertingMarks

noncomputable section
open Finset
namespace Runner
namespace Twelve
variable {p A B C : ℕ} {D : Coeff p} {t s : D.cover.K}

lemma usingPair (hb : 0 < B) (hc : 0 < C) (ha : A=B+C) (hc₀ : ord p C = 0)
    (ht : t^4 = -(B:D.cover.K)/(C:D.cover.K)) (hs : s=D.cover.i*t)
    (M : Mark D.cover t) (N : Mark D.cover s) {x y g : ℝ}
    (hm : D.zeroWeight M x) (hn : D.zeroWeight N y) (he : (x+y)/2 ≤ g) :
    Test p (ord p A) (ord p (A*(B*C))) g := by
  subst s
  exact ⟨D.cover,t,D.makeStem hb hc ha hc₀ t ht,M,N,x,y,D.allows hm,D.allows hn,he⟩

lemma fromPair (h : SumData A B C) (ht : t^4 = -(B:D.cover.K)/(C:D.cover.K))
    (M : Mark D.cover t) (N : Mark D.cover (D.cover.i*t)) {x y g : ℝ}
    (hm : D.zeroWeight M x) (hn : D.zeroWeight N y) (he : (x+y)/2 ≤ g) :
    Test p (ord p A) (ord p (A*(B*C))) g := by
  by_cases hc : ord p C = 0
  · exact usingPair h.pb h.pc h.equation hc ht rfl M N hm hn he
  have hb : ord p B = 0 := by
    have hp := Nat.mem_primeFactors.mp (ord_prime_mem.mp (Nat.pos_of_ne_zero hc))
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    have bad := Nat.dvd_gcd hd hp.2.1
    rw [h.bc.gcd_eq_one] at bad
    exact hp.1.not_dvd_one bad
  have n₄ : t^4 ≠ 0 := by
    rw [ht]
    exact div_ne_zero (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr h.pb.ne'))
      (Nat.cast_ne_zero.mpr h.pc.ne')
  have nt : t ≠ 0 := fun e => n₄ (by simp [e])
  rw [Nat.mul_comm B C]
  exact usingPair (D:=D) h.pc h.pb (by rw [h.equation,Nat.add_comm B])
    hb (reverseRatio ht) (adjacent D.cover t).symm
    (N.inverted (mul_ne_zero D.cover.i_nz nt)) (M.inverted nt) (x:=y) (y:=x)
    hn hm (by linarith)

end Twelve
end Runner
