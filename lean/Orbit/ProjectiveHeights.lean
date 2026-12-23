import Orbit.RelationLine
import Orbit.Compression
import Orbit.Acoustic

noncomputable section
open Finset
namespace Runner
namespace Trio
open Slot

variable {a b p h : ℕ} {u v : Cell} {S : Finset ℕ}

lemma order_div (hd : a ∣ b) (p : ℕ) : ord p (b/a) = ord p b - ord p a := by
  simp only [ord,Nat.factorization_div hd,Finsupp.tsub_apply]

lemma common_order (ha : 0 < a) (hb : 0 < b) (p : ℕ) :
    ord p (Nat.gcd a b) = min (ord p a) (ord p b) := by
  simp only [ord,Nat.factorization_gcd ha.ne' hb.ne',Finsupp.inf_apply]

lemma Positive.common (hu : Positive u) (p : ℕ) :
    ord p (gcd₃ u) = min (ord p u.1) (min (ord p u.2.1) (ord p u.2.2)) := by
  have h1 : 0 < u.1 := hu x
  have h2 : 0 < u.2.1 := hu y
  have h3 : 0 < u.2.2 := hu z
  rw [gcd₃,common_order h1 (Nat.gcd_pos_of_pos_left _ h2),common_order h2 h3]

lemma Positive.least (hu : Positive u) (p : ℕ) :
    ∃ a, ord p (at₃ u a) = ord p (gcd₃ u) := by
  rw [hu.common]
  rcases min_choice (ord p u.1) (min (ord p u.2.1) (ord p u.2.2)) with g|g
  · exact ⟨x,g.symm⟩
  rcases min_choice (ord p u.2.1) (ord p u.2.2) with h|h
  · exact ⟨y,(g.trans h).symm⟩
  exact ⟨z,(g.trans h).symm⟩

lemma Positive.le_order (hu : Positive u) (p : ℕ) (a : Slot) :
    ord p (gcd₃ u) ≤ ord p (at₃ u a) :=
  (Nat.factorization_le_iff_dvd hu.gcd.ne' (hu a).ne').mpr (gcd₃_dvd u a) p

lemma Positive.red_le (hu : Positive u) (a b : Slot) :
    red (at₃ u a) (at₃ u b) ≤ span₃ u := by
  have h := Nat.dvd_gcd (gcd₃_dvd u a) (gcd₃_dvd u b)
  exact (Nat.div_le_div_left (Nat.le_of_dvd
    (Nat.gcd_pos_of_pos_left (at₃ u b) (hu a)) h) hu.gcd).trans
    (Nat.div_le_div_right (coord_top u a))

lemma Positive.high_le (hu : Positive u) : high u.1 u.2.1 ≤ span₃ u :=
  max_le (hu.red_le x y) (hu.red_le y x)

def compressed (S : Finset ℕ) (u : Cell) : Cell := (code S u.1,code S u.2.1,code S u.2.2)

lemma at_compressed (S : Finset ℕ) (u : Cell) (a : Slot) :
    at₃ (compressed S u) a = code S (at₃ u a) := by cases a <;> rfl
lemma compressed_pos (S : Finset ℕ) (u : Cell) : Positive (compressed S u) :=
  fun a => by rw [at_compressed];exact code_pos ..

lemma compressed_inj (hs : PosSet S) : Set.InjOn (compressed S) ↑(project S) := by
  intro u hu v hv e
  refine at₃_ext fun a => code_inj hs (mem_project.mp hu a) (mem_project.mp hv a) ?_
  rw [← at_compressed,← at_compressed,e]

lemma code_divides (H : ValGap h S) (hs : PosSet S) (hu : u ∈ project S) (a : Slot) :
    at₃ (lowered (compressed S u)) a ^ h ∣ at₃ (lowered u) a := by
  have hr := compressed_pos S u
  have hp := project_pos hs hu
  apply (Nat.factorization_le_iff_dvd (pow_pos (hr.lower a) h).ne' (hp.lower a).ne').mp
  intro p
  obtain ⟨b,hb⟩ := hr.least p
  change ord p (_ ^ h) ≤ ord p _
  rw [ord_pow,at_lowered,at_lowered,order_div (gcd₃_dvd ..),order_div (gcd₃_dvd ..),
    ← hb,at_compressed,at_compressed]
  exact (H.diff (mem_project.mp hu a) (at₃ u b) p).trans (Nat.sub_le_sub_left (hp.le_order p b) _)

lemma compressed_height (H : ValGap h S) (hs : PosSet S) (hu : u ∈ project S) :
    span₃ (compressed S u) ^ h ≤ span₃ u := by
  have hp := project_pos hs hu
  rw [(compressed_pos S u).span,hp.span]
  obtain ⟨a,ha⟩ := top_attained (lowered (compressed S u))
  rw [← ha]
  exact (Nat.le_of_dvd (hp.lower a) (code_divides H hs hu a)).trans (coord_top ..)

end Trio
end Runner
