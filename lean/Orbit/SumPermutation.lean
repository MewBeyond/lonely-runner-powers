import Orbit.GlobalLoss
import Orbit.InitialPositions

noncomputable section
open Finset
namespace Runner
namespace Trio
open Slot Twelve

def volume₃ (t : Cell) := t.1*(t.2.1*t.2.2)
def Adds (t : Cell) :=
  t.1=t.2.1+t.2.2 ∨ t.2.1=t.1+t.2.2 ∨ t.2.2=t.1+t.2.1

variable {a b c : ℕ} {u t : Cell}

lemma volume₃_pos (hu : Positive u) : 0 < volume₃ u :=
  Nat.mul_pos (hu x) (Nat.mul_pos (hu y) (hu z))

lemma permuted (ha : a=b+c) (hb : 0<b) (hc : 0<c) (hg : gcd₃ (a,b,c) = 1) :
    SumData a b c := by
  have he : b.Coprime c := by
    rw [show gcd₃ (a,b,c)=Nat.gcd a (Nat.gcd b c) from rfl,ha,Nat.gcd_eq_right
      (dvd_add (Nat.gcd_dvd_left b c) (Nat.gcd_dvd_right b c))] at hg
    exact hg
  refine ⟨ha,hb,hc,?_,?_,he⟩
  · rw [ha,add_comm,Nat.coprime_add_self_left];exact he.symm
  rw [ha,Nat.coprime_add_self_left];exact he

lemma Adds.orient (hp : Positive t) (hr : gcd₃ t = 1) (hh : Adds t) :
    ∃ B C, SumData (top₃ t) B C ∧ volume₃ t = top₃ t*(B*C) := by
  obtain ⟨a,b,c⟩ := t
  have ha : 0<a := hp x
  have hb : 0<b := hp y
  have hc : 0<c := hp z
  simp only [Adds] at hh
  simp only [gcd₃] at hr
  simp only [top₃,volume₃]
  rcases hh with h|h|h
  · rw [max_eq_left (by omega : max b c ≤ a)]
    exact ⟨b,c,permuted h hb hc hr,rfl⟩
  · rw [max_eq_left (by omega : c ≤ b),max_eq_right (by omega : a ≤ b)]
    refine ⟨a,c,permuted h ha hc ?_,by ring⟩
    simp only [gcd₃]
    rwa [← Nat.gcd_assoc,Nat.gcd_comm b a,Nat.gcd_assoc]
  rw [max_eq_right (by omega : b ≤ c),max_eq_right (by omega : a ≤ c)]
  refine ⟨a,b,permuted h ha hb ?_,by ring⟩
  simp only [gcd₃]
  rwa [Nat.gcd_comm c _,Nat.gcd_assoc]

lemma Adds.reduce (hp : Positive u) (h : Adds u) : Adds (lowered u) := by
  have hn := hp.gcd
  rw [← scale_lowered u] at h
  simp only [Adds,scale₃,← mul_add,mul_right_inj' hn.ne'] at h
  exact h

lemma abs_add {a b c : ℤ} (h : a+b+c = 0) :
    Adds (a.natAbs,b.natAbs,c.natAbs) := by
  simp only [Adds];omega

end Trio
end Runner
