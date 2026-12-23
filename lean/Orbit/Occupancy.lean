import Orbit.Tally

noncomputable section
open Finset
namespace Runner
open Mark

def load (S : Finset ℕ) (f : Panel) (I : Schedule) (t : ℝ) :=
  ∑ z ∈ slots S, light f z * (I z.1).test (t-center z)
def occupied (S : Finset ℕ) (f : Panel) (I : Schedule) := {t | 0 < load S f I t}
def excess (x : ℝ) := max (x-1) 0

variable {D : ℕ} {S : Finset ℕ} {f : Panel} {I : Schedule} {k M T Z η e : ℝ}

lemma load_tame (S : Finset ℕ) (f : Panel) (I : Schedule) : Tame (load S f I) :=
  Tame.sum (F:=fun z t => light f z * (I z.1).test (t-center z))
    fun z _ => ((I z.1).tame.comp (u:=fun t => t-center z) (by fun_prop)).scale _

lemma load_per (S : Finset ℕ) (f : Panel) (I : Schedule) :
    Function.Periodic (load S f I) 1 := by
  intro t
  exact sum_congr rfl fun z _ => congrArg _ (((I z.1).per.sub_const (center z)) t)

lemma occupied_meas (S : Finset ℕ) (f : Panel) (I : Schedule) :
    MeasurableSet (occupied S f I) :=
  measurableSet_lt measurable_const (load_tame S f I).meas

lemma load_avg (h : shortDeck S I) (f : Panel) :
    avg 0 1 (load S f I) = totalMass S f I := by
  let F := fun (z : Slot) t => light f z * (I z.1).test (t-center z)
  have H (z) (_ : z ∈ slots S) : Band 0 1 (F z) :=
    (((I z.1).tame.comp (u:=fun t => t-center z) (by fun_prop)).scale _).band ..
  rw [totalMass_eq]
  refine (avg_sum H).trans (sum_congr rfl fun z hz => ?_)
  unfold F
  rw [avg_scale,(I z.1).test_mean ((h z.1 (mem_slots.mp hz).1).trans (by norm_num))]

lemma Layout.excess_eq (L : Layout D S k M f I) (x : ℝ) :
    excess (load S f I x) = load S f I x - chi (occupied S f I) x := by
  have he (z) (hz : z ∈ slots S) :
      light f z * (I z.1).test (x-center z) =
        bit (light f z * (I z.1).test (x-center z) = 1) := by
    rcases L.binary z hz with h|h <;>
      rcases (I z.1).test_bit (x-center z) with e|e <;> simp [h,e,bit]
  have h0 : ∃ n : ℕ, load S f I x = (n:ℝ) :=
    ⟨_,(sum_congr rfl he).trans (sum_bit ..)⟩
  obtain ⟨n,hn⟩ := h0
  by_cases h : n=0
  · have e : x ∉ occupied S f I := by simp [occupied,hn,h]
    rw [chi_out e,hn,h,excess];norm_num
  have e : 1 ≤ load S f I x := hn.ge.trans' (by exact_mod_cast Nat.pos_of_ne_zero h)
  have g : x ∈ occupied S f I := zero_lt_one.trans_le e
  rw [chi_pos g,excess,max_eq_left (sub_nonneg.mpr e)]

def overAt (S : Finset ℕ) (f : Panel) (I : Schedule) (d : ℝ) (p : Sample) :=
  excess (load S f I (p.2+d*p.1))

lemma Layout.over_tame (L : Layout D S k M f I) (d : ℝ) : Tame (overAt S f I d) := by
  unfold overAt
  simp_rw [L.excess_eq]
  exact ((load_tame S f I).sub (Tame.of_chi (occupied_meas ..))).comp
    (u:=fun p : Sample => p.2+d*p.1) (by fun_prop)

lemma Layout.over_mean (L : Layout D S k M f I) (H : Step η T) (h : shortDeck S I) (d : ℝ) :
    scan η T (overAt S f I d) = totalMass S f I - area (occupied S f I) := by
  refine H.mean_free fun s => ?_
  have he : Function.Periodic (fun t => excess (load S f I t)) 1 :=
    (load_per S f I).comp excess
  apply Eq.trans (b:=avg 0 1 (fun t => excess (load S f I t)))
  · simpa [overAt,add_comm] using turn_translate he (d*s)
  simp_rw [L.excess_eq]
  rw [avg_sub ((load_tame ..).band ..) (Band.chi' _ _ (occupied_meas ..)),
    load_avg h,avg_chi _ _ (occupied_meas ..)]
  rfl

def seenL (x : Mark → ℝ) := x first + x early + x full
def seenM (x : Mark → ℝ) := x solo + x early + x late + x full
def seenR (x : Mark → ℝ) := x last + x late + x full

def counts (S : Finset ℕ) (f : Panel) (I : Schedule) (p : Sample) (i : Mark) :=
  tally S f I i p

lemma left_view (hs : shortDeck S I) (f : Panel) (p : Sample) (h : 0 ≤ p.1) :
    load S f I (p.2+(-1)*p.1) = seenL (counts S f I p) := by
  unfold seenL counts tally single load
  rw [← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun z hz => ?_
  have hu : (I z.1).len ≤ 1 := (hs _ (mem_slots.mp hz).1).trans (by norm_num)
  simp only [moving_tick,show p.2+(-1)*p.1-center z=p.2-center z-p.1 by ring,
    Tile.first_time hu h,mul_add]

lemma middle_view (hs : shortDeck S I) (f : Panel) (p : Sample) :
    load S f I (p.2+0*p.1) = seenM (counts S f I p) := by
  unfold seenM counts tally single load
  rw [← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun z hz => ?_
  have hu : (I z.1).len ≤ 1 := (hs _ (mem_slots.mp hz).1).trans (by norm_num)
  simp only [moving_tick,zero_mul,add_zero,Tile.middle_time hu p.1,mul_add]

lemma right_view (hs : shortDeck S I) (f : Panel) (p : Sample) (h : 0 ≤ p.1) :
    load S f I (p.2+1*p.1) = seenR (counts S f I p) := by
  unfold seenR counts tally single load
  rw [← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun z hz => ?_
  have hu : (I z.1).len ≤ 1 := (hs _ (mem_slots.mp hz).1).trans (by norm_num)
  simp only [moving_tick,show p.2+1*p.1-center z=p.2-center z+p.1 by ring,
    Tile.last_time hu h,mul_add]

end Runner
