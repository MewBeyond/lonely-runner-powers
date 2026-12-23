import Orbit.Squares
import Orbit.Uniform
import Orbit.HighAlternative

noncomputable section
open Finset Filter MeasureTheory
set_option autoImplicit false

/-!
# Good times for lonely runners with sparse multiples and separated valuations

Speeds are distinct positive integers. In $G_h$, unequal valuations at
the same prime differ by at least $h$. A time is good if every shifted
distance to the nearest integer strictly exceeds the stated radius.
Write $\mathrm{ML}$ for the largest minimum distance at zero phase.
Theorems 1 and 2 are unconditional. For $|V_k|\le k$, suppose that
$V_k$ contains $o(k)$ multiples $dj$ with $1\le j\le Ck$, uniformly in
positive integers $d$ for each fixed $C\ge1$. For phases in
$D^{-1}\mathbb Z$ with fixed positive integer $D$ and varying
$0<\mu\le M$ with fixed $M>0$ and $\mu|V_k|/k\le1.508$, the proportion
of good times at $\mu/(2k)$ has limit inferior at least $10^{-10}$.
In particular $k\,\mathrm{ML}>0.754$ for all sufficiently large sets
of $k$ speeds in $G_2$, including squares. For any $k\ge2$ speeds at
zero phase, $2k\,\mathrm{ML}>1+5\cdot10^{-7}$ and the good proportion
at $1/(2k)$ exceeds $1/4000000$.
For $k$ speeds with arbitrary real phases the good proportion at
$13/(12k)$ exceeds $1/1000$ in two conditional cases.
Theorem 3 assumes only P for $G_3$ and $k\ge2^{2^{26(18+15\cdot2^{36})}}$.
Theorem 4 assumes only P and O for $G_4$ and $k\ge2^{500000}$.

Both inputs refer to openai/math at commit
$\mathtt{25d68c071b4859f800ddbe07a3d51f37830104d2}$.
P denotes the rational single-interval case of Theorem 2.1 and
Lemma 2.2 in blob $\mathtt{35e2df39e877a246ec713b755ec3d49077cfd6c3}$,
lines 663 to 853 and 938 to 952. O denotes the $X$ comparison and
local estimates for positive primitive integer sums in Sections 3 to 6
of blob $\mathtt{45b9668f2eb9f6341586a3dc16d1b65d7ddaf8f5}$, lines 711 to 2690.

The four statements below use ordinary Lebesgue measure on [0,1),
a distance defined by the infimum over all integers, the supremum
over this same period, Nat floors and absolute differences of
padicValNat values. The first two require no comparison input.

The last two quantify explicitly over proofs of Rational.PInput
and, only for Theorem 4, Twelve.OInput. These are restricted
consequences of the designated sources. Their reductions to the
forms used by the counting arguments are proved in Orbit.PComparison
and Orbit.XComparison. The statements retain existence of local
data, continuous pivot readings and spectral inequalities. They
do not assert a bound for a count of directions, relations, sums
of powerful numbers or any good-time event.
-/

namespace Runner.Article

def dist (x : ℝ) := sInf (Set.range fun n : ℤ => |x - n|)

def proportion (S : Finset ℕ) (c : ℕ → ℝ) (b : ℝ) :=
  volume.real {t : ℝ | t ∈ Set.Ico 0 1 ∧ ∀ v ∈ S, b < dist (v*t-c v)}

def peak (S : Finset ℕ) :=
  sSup ((fun t : ℝ => if h : S.Nonempty then S.inf' h (fun v => dist (v*t)) else 0)
    '' Set.Ico 0 1)

def separated (h : ℕ) (S : Finset ℕ) :=
  ∀ p : ℕ, Nat.Prime p → ∀ v ∈ S, ∀ w ∈ S, padicValNat p v ≠ padicValNat p w →
    (h:ℤ) ≤ |(padicValNat p v:ℤ) - (padicValNat p w:ℤ)|

def count (S : Finset ℕ) (d : ℕ) (C : ℝ) (k : ℕ) :=
  (S.filter (fun v => ∃ j ∈ Icc 1 ⌊C*k⌋₊, v=d*j)).card

def sparse (V : ℕ → Finset ℕ) :=
  ∀ C : ℝ, 1 ≤ C → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ k : ℕ in atTop, ∀ d : ℕ, 0 < d → (count (V k) d C k:ℝ) ≤ ε*k

def phases (S : Finset ℕ) (D : ℕ) (c : ℕ → ℝ) :=
  ∀ v ∈ S, ∃ z : ℤ, c v = (z:ℝ)/D

variable {k h D : ℕ} {S : Finset ℕ} {c : ℕ → ℝ} {V : ℕ → Finset ℕ}

lemma dist_wrap (x : ℝ) : dist x = wrap x := (wrap_min x).csInf_eq

lemma proportion_eq (hk : 0 < k) (x : ℝ) :
    proportion S c (x/(2*k)) = survival k S c x := by
  have h : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  rw [survival_period h]
  unfold proportion
  simp_rw [dist_wrap]
  congr 1
  ext t
  refine and_congr_right fun _ => ?_
  exact ⟨fun e v hv n => (e v hv).trans_le (wrap_le _ n),
    fun e v hv => e v hv (round _)⟩

lemma peak_eq (hs : S.Nonempty) : peak S = ML S := by
  obtain ⟨t,_,ht,h⟩ := ML_attained hs
  have e : peak S = sSup (clearance S '' Set.Ico (0:ℝ) 1) := by
    unfold peak clearance
    simp_rw [dist_wrap]
  rw [e]
  exact IsGreatest.csSup_eq
    ⟨⟨Int.fract t,⟨Int.fract_nonneg _,Int.fract_lt_one _⟩,(clearance_turn hs t).symm.trans ht⟩,
      by rintro _ ⟨x,_,rfl⟩; exact h x⟩

lemma separated_iff : separated h S ↔ ValGap h S := by
  constructor
  · intro g v hv w hw p hp e
    have y := g p hp v hv w hw
    simp only [ord,Nat.factorization_def _ hp] at e ⊢
    specialize y (ne_of_lt e)
    rw [abs_of_neg (by omega)] at y
    omega
  intro g p hp v hv w hw e
  rcases lt_or_gt_of_ne e with y|y
  · have r := g v hv w hw p hp
    simp only [ord,Nat.factorization_def _ hp] at r
    rw [abs_of_neg (by omega)]
    omega
  have r := g w hw v hv p hp
  simp only [ord,Nat.factorization_def _ hp] at r
  rw [abs_of_pos (by omega)]
  omega

lemma count_eq (S : Finset ℕ) (k : ℕ) {C : ℝ} (hC : 1 ≤ C)
    {d : ℕ} (hd : 0 < d) : count S d C k = (progression S d (C*k)).card := by
  unfold count
  congr 1
  ext v
  rw [mem_filter,mem_progression]
  refine and_congr_right fun _ => ?_
  have hc : 0 ≤ C*(k:ℝ) := mul_nonneg (by linarith) (by positivity)
  constructor
  · rintro ⟨j,hj,rfl⟩
    rw [mem_Icc,Nat.le_floor_iff hc] at hj
    exact ⟨dvd_mul_right _ _,by rw [Nat.mul_div_cancel_left _ hd];exact hj.1,
      by rw [Nat.mul_div_cancel_left _ hd];exact hj.2⟩
  rintro ⟨g,y,u⟩
  exact ⟨v/d,mem_Icc.mpr ⟨y,(Nat.le_floor_iff hc).mpr u⟩,(Nat.mul_div_cancel' g).symm⟩

lemma sparse_iff : sparse V ↔ Thin V := by
  constructor
  · intro a C hC ε he
    filter_upwards [a C hC ε he] with i hi
    intro d hd
    simpa only [count_eq _ _ hC hd] using hi d hd
  intro a C hC ε he
  filter_upwards [a C hC ε he] with i hi
  intro d hd
  rw [count_eq _ _ hC hd]
  exact hi d hd

lemma phases_iff (hd : 0 < D) : phases S D c ↔ Lattice D S c := by
  unfold phases Lattice
  have h : 0 < (D:ℝ) := Nat.cast_pos.mpr hd
  simp_rw [eq_div_iff h.ne',mul_comm (c _) (D:ℝ)]

/-- Theorem 1. The quantifiers allow different shifts and widths for every k. -/
theorem one {M : ℝ} (hd : 0 < D) (hm : 0 < M) (hv : sparse V)
    (shift : ℕ → ℕ → ℝ) (μ : ℕ → ℝ)
    (H : ∀ᶠ k : ℕ in atTop, (V k).card ≤ k ∧ (∀ v ∈ V k, 0 < v) ∧
      phases (V k) D (shift k) ∧ 0 < μ k ∧ μ k ≤ M ∧ μ k*(V k).card/k ≤ 1.508) :
    1/10^10 ≤ liminf (fun k : ℕ => proportion (V k) (shift k) (μ k/(2*k))) atTop := by
  have e : ∀ᶠ k : ℕ in atTop,
      proportion (V k) (shift k) (μ k/(2*k)) = survival k (V k) (shift k) (μ k) :=
    (eventually_ge_atTop 1).mono fun i hi => proportion_eq hi _
  rw [liminf_congr e,show (1:ℝ)/10^10 = 1/10000000000 by norm_num]
  apply sparse_survival hd hm (sparse_iff.mp hv) shift μ
  filter_upwards [H] with i h
  obtain ⟨size,positive,lat,lower,upper,product⟩ := h
  exact ⟨size,positive,(phases_iff hd).mp lat,lower,upper,
    le_trans product (by norm_num)⟩

/-- The square-speed corollary, uniform in the speed set. -/
theorem one_gap :
    ∀ᶠ k : ℕ in atTop, ∀ S : Finset ℕ, S.card=k →
      (∀ v ∈ S, 0 < v) → (separated 2 S ∨ ∀ v ∈ S, ∃ n : ℕ, v=n^2) →
        1/10^10 < proportion S 0 (0.754/k) ∧ 0.754 < k*peak S := by
  filter_upwards [gap_two,eventually_ge_atTop 1] with i r hi
  intro U n a b
  have e := r U n a (b.elim separated_iff.mp (fun h => Powers.gap h))
  have hn : U.Nonempty := card_pos.mp (n.symm ▸ hi)
  rw [peak_eq hn,show (0.754:ℝ)/i = (1508/1000)/(2*i) by ring,proportion_eq hi]
  norm_num at e ⊢
  exact e

/-- Theorem 2. Both the good-time inequality and the improvement in
maximum loneliness are strict, with no separation requirement. -/
theorem two (hk : 2 ≤ k) (hn : S.card=k) (hs : ∀ v ∈ S, 0 < v) :
    (∀ x : ℝ, 1 ≤ x → x ≤ 2 →
      x^2*(1/4000000-(x-1)/2) < proportion S 0 (x/(2*k))) ∧
    1/4000000 < proportion S 0 (1/(2*k)) ∧
    1+5/10^7 < 2*k*peak S := by
  have s : 2 ≤ (k:ℝ) := by exact_mod_cast hk
  have n : (S.card:ℝ) = k := by rw [hn]
  have p : 0 < k := by omega
  refine ⟨fun x hx hu => ?_,?_,?_⟩
  · rw [proportion_eq p]
    exact uniform_survival s hs n hx hu
  · rw [proportion_eq p]
    exact uniform_turn s hs n
  rw [peak_eq (show S.Nonempty from card_pos.mp (by omega))]
  exact lt_of_le_of_lt (by norm_num) (uniform_gap s hs n)

def high (S : Finset ℕ) (k : ℕ) :=
  13/(12*(k:ℝ)) < peak S ∧ 1/(k:ℝ) < peak S ∧ 1/((k:ℝ)+1) < peak S

lemma shift13 (hk : 0 < k) : proportion S c (13/(12*(k:ℝ))) = survival k S c (13/6) := by
  rw [← proportion_eq hk]
  ring_nf

lemma high_iff (h : 0 < k) (hn : S.card=k) : high S k ↔ HighAlternative k S := by
  unfold high HighAlternative
  rw [peak_eq (show S.Nonempty from card_pos.mp (by omega))]

lemma tower_bound (n m : ℕ) (e : m=n) (h : 2^(2^n : ℕ) ≤ k) : tower m ≤ k := by
  subst m
  exact h

/-- Theorem 3. All real phases for the measure estimate.
The peak concerns zero phases only. -/
theorem three (hp : Rational.PInput)
    (hk : 2^(2^(26*(18+15*2^36) : ℕ) : ℕ) ≤ k)
    (hn : S.card=k) (hs : ∀ v ∈ S, 0 < v)
    (hv : separated 3 S ∨ ∀ v ∈ S, ∃ n : ℕ, v=n^3) :
    (∀ u : ℕ → ℝ, 1/1000 < proportion S u (13/(12*(k:ℝ)))) ∧ high S k := by
  have hk : cubicThreshold ≤ k :=
    tower_bound (26*(18+15*2^36)) (26*Trio.cubicIndex) rfl hk
  have h := hv.elim separated_iff.mp (fun e => Powers.gap e)
  have k₁ := cubic_pos.trans_le hk
  exact ⟨fun u => by rw [shift13 k₁]; exact cubic_survival hp hk hn hs h u,
    (high_iff k₁ hn).mpr (cubic_high hp hk hn hs h)⟩

/-- Theorem 4, with the same conventions. The degree in the power
subfamily is common to all speeds in the set. -/
theorem four (hp : Rational.PInput) (ho : Twelve.OInput) (hk : 2^500000 ≤ k)
    (hn : S.card=k) (hs : ∀ v ∈ S, 0 < v)
    (hv : separated 4 S ∨ ∃ h : ℕ, 4 ≤ h ∧ ∀ v ∈ S, ∃ n : ℕ, v=n^h) :
    (∀ u : ℕ → ℝ, 1/1000 < proportion S u (13/(12*(k:ℝ)))) ∧ high S k := by
  have hk : quarticThreshold ≤ k := by unfold quarticThreshold;exact hk
  have h : ValGap 4 S := by
    rcases hv with e|⟨_,hl,e⟩
    · exact separated_iff.mp e
    exact (Powers.gap e).weaken hl
  have k₁ := quartic_pos.trans_le hk
  exact ⟨fun u => by rw [shift13 k₁]; exact quartic_survival hp ho hk hn hs h u,
    (high_iff k₁ hn).mpr (quartic_high hp ho hk hn hs h)⟩

/-- The product constraint on the width does not by itself give
Theorem 1. Take V constant and μ equal to k. -/
theorem growing_width :
    sparse (fun _ => {1}) ∧ ∀ k : ℕ, 0 < k →
      ((k:ℝ)*({1} : Finset ℕ).card/k ≤ 1.508 ∧
       proportion {1} 0 ((k:ℝ)/(2*k)) = 0) := by
  constructor
  · intro C _ ε he
    filter_upwards [eventual_nat_bound (1/ε)] with i hi
    intro d _
    have e : count {1} d C i ≤ 1 :=
      le_trans (card_le_card (filter_subset ..)) (card_singleton 1).le
    exact le_trans (by exact_mod_cast e : (count {1} d C i:ℝ) ≤ 1)
      (by rw [mul_comm];exact (div_le_iff₀ he).mp hi)
  intro k hk
  have h : (0:ℝ)<k := Nat.cast_pos.mpr hk
  constructor
  · rw [card_singleton,Nat.cast_one,mul_one,div_self h.ne']
    norm_num
  rw [show (k:ℝ)/(2*k) = 1/2 by field_simp]
  have e (x : ℝ) : ¬(1:ℝ)/2 < dist x := by
    rw [dist_wrap]
    exact (abs_sub_round x).not_gt
  simp only [one_div] at e
  simp [proportion,e]

/-! Exact outer interfaces, with the stability, shift, measurement and
place-weight quantifiers exposed. A Table is indexed by slot and layer.
The relation D.Column reads the two rows of the original lattice. The
predicate LowFibre retains twelve zero-weight chart tests. -/
namespace Sources
open Rational

theorem height :
    PInput ↔
    ∀ (A : Profile) (F : Frame),
      (∀ u : Line, u ≠ 0 →
        2*((if wedge mark u=0 then A.mass else 0) +
        ∑ p ∈ A.I.filter (fun p => wedge (A.α p) u = 0), A.w p) ≤ A.mass + A.weight) →
      ∀ β : ℕ → Line, (∀ p, wedge (A.first p) (β p) = 1) →
      ∃ (J : Finset ℕ) (f : ℕ → Table),
        A.I ⊆ J ∧ (∀ p, Nat.Prime p → (p:ℝ) ≤ A.T → p ∈ J) ∧
        (∀ p ∈ J, Nat.Prime p ∧ ∃ D : WittData p,
          ∀ s ∈ range (⌊A.T⌋₊+1), ∀ j ∈ range A.a,
          Continuous (f p s j) ∧ (1 < Rational.cut p s A.T →
            ∀ q : ℚ, 0 ≤ (q:ℝ)*Real.log p →
              D.Column (A.first p) (β p) A.a j ((q:ℝ)*Real.log p)
                (f p s j ((q:ℝ)*Real.log p)))) ∧
        (∑ p ∈ J, (Rational.gain p A.a A.T (shifted p (A.rate p) (f p)) -
          Rational.overlap p A.a A.T/2 - A.rate p * F.height (A.first p))) ≤
          A.mass * F.height mark + (arch A.a A.T + reflection A.a A.T)/2 := Iff.rfl

open Twelve

theorem x_cover :
    OInput ↔
    ∀ A B C : ℕ, SumData A B C →
      ∃ (Z : ℝ) (f : ℕ → Places),
        (0 < Z ∧ Z^3 = 3*Z+2*(Real.sqrt (B/(A:ℝ))+Real.sqrt (C/(A:ℝ)))) ∧
        (∀ p ∈ Inputs A B C, ∀ v ∈ (f p).sites,
          let m := ord p (A*(B*C))
          if m=1 ∨ m=2 then LowFibre p B C ((f p).g v)
          else highRate p (ord p A) m ((f p).g v)) ∧
        ∑ p ∈ Inputs A B C, (∑ v ∈ (f p).sites, (f p).w v*(G*ord p A))*Real.log p <
          Real.log A/12 + Real.log Z/2 + Real.log 3/4 - 31891/100000 +
          ∑ p ∈ Inputs A B C, (∑ v ∈ (f p).sites, (f p).w v*
            (G*ord p A - (f p).g v))*Real.log p := Iff.rfl

end Sources
end Runner.Article
