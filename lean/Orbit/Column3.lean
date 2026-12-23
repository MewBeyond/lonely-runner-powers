import Orbit.Columns

noncomputable section
open Finset
namespace Runner.Column
open Mark

/- Successive exact squares for the range from 9 to 20. -/
set_option maxHeartbeats 2000000 in
lemma psd₃ (a b c d e f : ℝ) :
    0 ≤ col₃.form a b c d e f := by
  have h : col₃.form a b c d e f =
      (9879*a+5000*b+5000*c-13090*d+5000*e-30200*f)^2*(2/9879)+
      (166537801*b+48790000*c-88028519*d-268928519*e-135866917*f)^2*(1/1645226936079)+
      (1103301936079*c+2153405150000*d-1937337220090*e-2148413005200*f)^2*(2/183741478273639222279)+
      (96953132149437*d-56888404362878*e-939106475426*f)^2*(1/106968578409396980849837523)+
      (8211667921*e-192479294*f)^2*(680315/796146925112005591110477)+
      (f)^2*(694347860765/8211667921) := by
    norm_num [form,col₃]
    ring
  rw [h]
  positivity

set_option maxHeartbeats 1000000 in
lemma certified₃ {z : ℝ} (hl : 9 ≤ z) (hu : z ≤ 20) : col₃.Certified z where
  entries := by intro i j;cases i <;> cases j <;> norm_num [Q,col₃]
  above := by
    rw [form_eq]
    norm_num [profileVec,form,col₃]
    linarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu),hl,hu]
  small := small₃
  large := by
    intro x hx h6
    have ha := psd₃ (x first) (x solo) (x last) (x early) (x late) (x full)
    rw [← form_eq] at ha
    have hL : seenL x-1 ≤ excess (seenL x) := le_max_left ..
    have hM : seenM x-1 ≤ excess (seenM x) := le_max_left ..
    have hR : seenR x-1 ≤ excess (seenR x) := le_max_left ..
    unfold MainIneq
    rw [sum_six,diag_eq]
    rw [sum_six] at h6
    unfold seenL at hL ⊢
    unfold seenM at hM ⊢
    unfold seenR at hR ⊢
    norm_num [diag,col₃] at ha ⊢
    linarith only [ha,hL,hM,hR,h6,nonnegCounts hx first,nonnegCounts hx solo,
      nonnegCounts hx last,nonnegCounts hx early,nonnegCounts hx late,nonnegCounts hx full]
  cap_nn := by norm_num [col₃]
  size := by norm_num [weight,col₃]
  endpoint := by norm_num [weight,col₃,maxArea]

end Runner.Column
