import Orbit.Bits

noncomputable section
open Finset
namespace Runner
namespace Trio
open Hue
namespace World

variable {A : World} {i j v : ℕ} {s s' x x' : ℝ}

lemma hit_congr (a : A.view s b i x = A.view s' b i x') :
    A.hit s b i x ↔ A.hit s' b i x' := bit_inj a

lemma awake_congr (h : ∀ b, A.hit s b i x ↔ A.hit s' b i x') :
    A.awake s i x ↔ A.awake s' i x' :=
  or_congr (h false) (h true)

lemma elect_congr (hi : i ∈ A.S)
    (h : ∀ j ∈ A.near i, ∀ b, A.hit s b j x ↔ A.hit s' b j x') :
    A.elect s i x ↔ A.elect s' i x' := by
  refine and_congr (awake_congr (h _ (self_near hi))) ?_
  exact forall_congr' fun j => forall_congr' fun hj =>
    imp_congr_right fun _ => not_congr (awake_congr (h j hj))

lemma tag_congr (h : ∀ j ∈ A.near i, ∀ b, A.hit s b j x ↔ A.hit s' b j x')
    (a : Hue) : A.tag s i x a ↔ A.tag s' i x' a := by
  have e (b) : A.witnessAt s i x b ↔ A.witnessAt s' i x' b :=
    exists_congr fun j => and_congr_right fun hj => h _ hj b
  cases a <;> simp only [tag,e]

lemma keep_congr (hi : i ∈ A.S)
    (h : ∀ j ∈ A.S, ∀ b, A.hit s b j x ↔ A.hit s' b j x') :
    A.keep s i x ↔ A.keep s' i x' := by
  have e {j} (hj : j ∈ A.S) :=
    elect_congr hj (fun _ g => h _ (near_iff.mp g).1)
  exact and_congr (e hi) (forall_congr' fun j => forall_congr' fun hj =>
    imp_congr_right fun _ => imp_congr_left (e hj))

def tests (I : Finset ℕ) := I ×ˢ (univ : Finset Bool)
def viewVec (A : World) (s : ℝ) (p : ℕ × Bool) := A.view s p.2 p.1

lemma mark_congr (hi : i ∈ A.S)
    (h : ∀ j ∈ A.near i, ∀ b, A.hit s b j x ↔ A.hit s' b j x') (a : Hue) :
    A.marked s i a x = A.marked s' i a x' :=
  congrArg bit (propext (and_congr (elect_congr hi h) (tag_congr h a)))

lemma mark_listens (hi : i ∈ A.S) (s : ℝ) (a : Hue) :
    Listens (A.marked s i a) (tests (A.near i)) (A.viewVec s) :=
  fun _ _ h => mark_congr hi (fun j hj b => hit_congr
    (h (j,b) (mem_product.mpr ⟨hj,mem_univ _⟩))) a

lemma kept_listens (hi : i ∈ A.S) (s : ℝ) (a : Hue) :
    Listens (A.kept s i a) (tests A.S) (A.viewVec s) := by
  intro x y h
  have h' (j) (g : j ∈ A.S) (b) : A.hit s b j x ↔ A.hit s b j y :=
    hit_congr (h (j,b) (mem_product.mpr ⟨g,mem_univ _⟩))
  exact congrArg bit (propext (and_congr (keep_congr hi h')
    (tag_congr (fun _ g => h' _ (near_iff.mp g).1) a)))

lemma kept_ok (hi : i ∈ A.S) (s : ℝ) (a : Hue) : Tame (A.kept s i a) :=
  (kept_listens hi s a).tame (fun _ _ => view_ok ..)
    (fun _ _ _ => bit_cases _) (fun _ => bit_cases _)

lemma marked_ok (hi : i ∈ A.S) (s : ℝ) (a : Hue) : Tame (A.marked s i a) :=
  (mark_listens hi s a).tame (fun _ _ => view_ok ..)
    (fun _ _ _ => bit_cases _) (fun _ => bit_cases _)

lemma marked_per (hi : i ∈ A.S) (s : ℝ) (a : Hue) :
    Function.Periodic (A.marked s i a) 1 :=
  fun x => mark_listens hi s a _ _ (fun _ _ => view_per _ _ _ _ x)

end World
end Trio
end Runner
