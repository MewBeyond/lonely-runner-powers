import Orbit.AdaptiveOrders

noncomputable section
open Finset
namespace Runner
namespace Directions
open Rational

variable {C : Chart} {h W U D : ℕ} {I : Finset (Leaf C h W U)}

def primesOf (I : Finset (Leaf C h W U)) := I.biUnion fun l => l.R.primeFactors

def Owners (I : Finset (Leaf C h W U)) (f : ℕ → Leaf C h W U) :=
  ∀ p ∈ primesOf I, f p ∈ I ∧ p ∈ (f p).R.primeFactors

lemma owners_exist (hi : I.Nonempty) : ∃ f, Owners I f := by
  haveI : Nonempty (Leaf C h W U) := ⟨hi.choose⟩
  have he (p : ℕ) (hp : p ∈ primesOf I) : ∃ l ∈ I, p ∈ l.R.primeFactors :=
    mem_biUnion.mp hp
  choose! f hf using he
  exact ⟨f,hf⟩

variable {f : ℕ → Leaf C h W U}

lemma sum_owners (b : Room h W U D) (hc : Cluster D I) (hf : Owners I f) :
    ∑ l ∈ I, Real.log l.R ≤
    4 * ∑ p ∈ primesOf I, Rational.credit h (ord p (f p).R) p := by
  have ht : (I : Set _).PairwiseDisjoint (fun l : Leaf C h W U => l.R.primeFactors) := by
    intro x hx y hy e
    exact disjoint_left.mpr fun _ ha hb => e (hc.unique b.wp hx hy ha hb)
  rw [primesOf,sum_biUnion ht,mul_sum]
  apply sum_le_sum
  intro l hl
  have hg (p : ℕ) (hp : p ∈ l.R.primeFactors) : f p = l := by
    have := hf p (mem_biUnion.mpr ⟨l,hl,hp⟩)
    exact hc.unique b.wp this.1 hl this.2 hp
  refine le_trans (charge_four b l) (le_of_eq ?_)
  exact congrArg (fun v : ℝ => 4*v) (sum_congr rfl fun p hp => by rw [hg p hp])

lemma one_order (P₀ : Rational.P) (b : Room h W U D) (hc : Cluster D I)
    (hv : ∀ l ∈ I, viable C b l) (hf : Owners I f) (a : ℕ) (ha : a ∈ Icc 1 4) :
    (∑ p ∈ (primesOf I).filter (fun p => orderAt (f p) p = a),
      Rational.credit h (ord p (f p).R) p) ≤
      6 * scale h W D * (ambient C + 4*cost U) := by
  let J := (primesOf I).filter (fun p => orderAt (f p) p = a)
  have h₀ (p : ℕ) (hp : p ∈ J) := hf p (mem_filter.mp hp).1
  have hs (p : ℕ) (hp : p ∈ J) :
      (C.frame b.dp).height (f p).α ≤ a/2*(Real.log (2*scale h W D)-Real.log 2) := by
    obtain ⟨hi,hp'⟩ := h₀ p hp
    rw [← (mem_filter.mp hp).2]
    exact adaptive b (hc.fixed _ hi) (hv _ hi) hp'
  have he := contact P₀ (C.frame b.dp) (m:=fun p => known (f p) p)
    (mem_Icc.mp ha).1 b.span (ambient_nn C) (frame_height C b.dp)
    (fun p hp => primeSet _ p (h₀ p hp).2)
    (fun p _ => (f p).base) (fun p _ => (f p).nz)
    (fun p hp => (f p).reserve_power _ (h₀ p hp).2) hs
  refine le_trans (le_of_eq (sum_congr (rfl : J = J) ?_)) (he.trans ?_)
  · intro p hp
    have ⟨hm,hr⟩ := h₀ p hp
    exact ((mem_filter.mp hp).2 ▸ survives b (hc.fixed _ hm) (hv _ hm) hr).symm
  rw [show 3*(2*scale h W D)=6*scale h W D by ring]
  have ha' : (a:ℝ) ≤ 4 := by exact_mod_cast (mem_Icc.mp ha).2
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) (scale_pos ..).le)
  linarith only [mul_le_mul ha' b.log_scale
    (Real.log_nonneg (by linarith only [b.span])) (by norm_num)]

lemma cluster_budget (P₀ : Rational.P) (b : Room h W U D) (hc : Cluster D I)
    (hv : ∀ l ∈ I, viable C b l) :
    ∑ l ∈ I, Real.log l.R ≤ 96*scale h W D*(ambient C+4*cost U) := by
  rcases I.eq_empty_or_nonempty with he|he
  · rw [he,sum_empty]
    have := ambient_nn C
    have := cost_ge b.up
    have := scale_pos h W D
    positivity
  obtain ⟨f,hf⟩ := owners_exist he
  refine le_trans (sum_owners b hc hf) ?_
  have hm (p : ℕ) (hp : p ∈ primesOf I) : orderAt (f p) p ∈ Icc 1 4 := by
    obtain ⟨hi,hp⟩ := hf p hp
    have := exponent_lt b (hc.fixed _ hi) (hv _ hi) hp
    have := b.top
    rw [orderAt,mem_Icc]
    omega
  rw [← sum_fiberwise_of_maps_to hm]
  have h := sum_le_sum (one_order P₀ b hc hv hf)
  rw [sum_const,nsmul_eq_mul,Nat.card_Icc] at h
  norm_num at h
  linarith only [h]

end Directions
end Runner
