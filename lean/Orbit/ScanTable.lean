import Orbit.Certificates

noncomputable section
open Finset
namespace Runner
variable {D : ℕ} {S : Finset ℕ} {f : Panel} {I : Schedule}
    {k M T Z e η z : ℝ} {q : Column}

def corr (S : Finset ℕ) (f : Panel) (I : Schedule) (i j : Mark) :=
  distinctProd S (moving f I i) (moving f I j)

lemma corr_tame (S : Finset ℕ) (f : Panel) (I : Schedule) (i j : Mark) :
    Tame (corr S f I i j) :=
  (moving_readable S f I i).distinct_tame (moving_readable S f I j)

def contractQ (q : Column) (x : Mark → Mark → ℝ) :=
  ∑ i ∈ six, ∑ j ∈ six, q.Q i j * x i j

lemma cross_tame {F : Mark → Mark → Sample → ℝ} (h : ∀ i j, Tame (F i j)) (q : Column) :
    Tame (fun p => contractQ q (fun i j => F i j p)) :=
  Tame.sum (F:=fun i p => ∑ j ∈ six, q.Q i j * F i j p) fun i _ =>
    Tame.sum (F:=fun j p => q.Q i j * F i j p) fun j _ => (h i j).scale _

lemma scan_contract {F : Mark → Mark → Sample → ℝ} (h : ∀ i j, Tame (F i j))
    (q : Column) (η T : ℝ) :
    scan η T (fun p => contractQ q (fun i j => F i j p)) =
      contractQ q (fun i j => scan η T (F i j)) := by
  have h1 (i j : Mark) (_ : j ∈ six) := (h i j).scale (q.Q i j)
  have h2 (i : Mark) (_ : i ∈ six) :=
    Tame.sum (F:=fun j p => q.Q i j * F i j p) (h1 i)
  unfold contractQ
  refine (scan_sum (F:=fun i p => ∑ j ∈ six, q.Q i j * F i j p) h2 η T).trans
    (sum_congr rfl fun i _ => ?_)
  exact (scan_sum (F:=fun j p => q.Q i j * F i j p) (h1 i) η T).trans
    (sum_congr rfl fun _ _ => scan_scale ..)

lemma Column.Certified.at_sample (hc : q.Certified z)
    (H : Step η T) (L : Layout D S k M f I) (hs : shortDeck S I)
    (p : Sample) (hp : p.1 ∈ Set.Ioo T (stopAt η T)) :
    20000*((∑ i ∈ six, tally S f I i p)-1) ≤
      q.p*(overAt S f I (-1) p + overAt S f I 1 p) + q.s*overAt S f I 0 p +
      contractQ q (fun i j => corr S f I i j p) := by
  have h0 := (H.pos.trans hp.1).le
  unfold overAt
  rw [left_view hs f p h0,middle_view hs,right_view hs f p h0]
  have g : contractQ q (fun i j => corr S f I i j p) =
      q.quad (counts S f I p)-q.lin (counts S f I p) := by
    simp only [contractQ,corr,L.factorial H hs hp]
    exact q.factorial_eq (counts S f I p)
  rw [g,← add_sub_assoc,le_sub_iff_add_le]
  exact hc.ineq (counts S f I p) (L.tallies p)

lemma Column.Certified.average (hc : q.Certified z)
    (H : Step η T) (L : Layout D S k M f I) (hs : shortDeck S I) :
    20000*((∑ i ∈ six, scan η T (tally S f I i))-1) ≤
      q.weight*(totalMass S f I - area (occupied S f I)) +
      contractQ q (fun i j => scan η T (corr S f I i j)) := by
  have h1 (i) (_ : i ∈ six) := tally_tame S f I i
  have h2 := Tame.sum (F:=tally S f I) h1
  have h3 := (L.over_tame (-1)).add (L.over_tame 1)
  have h4 := (h3.scale q.p).add ((L.over_tame 0).scale q.s)
  have h5 := cross_tame (corr_tame S f I) q
  have hb := H.mono ((h2.sub (Tame.const 1)).scale 20000) (h4.add h5)
    fun p hp _ => hc.at_sample H L hs p hp
  rw [scan_scale,scan_sub h2 (Tame.const 1),H.scan_const,scan_sum h1,scan_add h4 h5,
    scan_contract (corr_tame S f I) q,scan_add (h3.scale q.p) ((L.over_tame 0).scale q.s),
    scan_scale,scan_scale,scan_add (L.over_tame (-1)) (L.over_tame 1)] at hb
  simp only [L.over_mean H hs] at hb
  apply hb.trans
  unfold weight
  exact le_of_eq (by ring)

end Runner
