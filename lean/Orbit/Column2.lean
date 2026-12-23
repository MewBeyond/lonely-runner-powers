import Orbit.Columns

noncomputable section
open Finset
namespace Runner.Column
open Mark

/- Successive exact squares for the range from 3 to 9. -/
set_option maxHeartbeats 2000000 in
lemma psd₂ (a b c d e f : ℝ) :
    0 ≤ col₂.form a b c d e f := by
  have h : col₂.form a b c d e f =
      (27478*a+10000*b+10000*c-54027*d+10000*e-54027*f)^2*(1/27478)+
      (964171763*b+87390000*c-278559443*d-598694443*e-827267625*f)^2*(1/13246755851857)+
      (22428761703714*c+30371017355000*d-51792063409601*e-27871826294601*f)^2*(1/21625178713776811027782)+
      (2018164805271181*d-1446349988111248*e+367365791614167*f)^2*(1/45264937496249686613344866234)+
      (65432522847*e+42037509053*f)^2*(2699783/264107229459835713626344614)+
      (f)^2*(2114793802814/65432522847) := by
    norm_num [form,col₂]
    ring
  rw [h]
  positivity

set_option maxHeartbeats 1000000 in
lemma certified₂ {z : ℝ} (hl : 3 ≤ z) (hu : z ≤ 9) : col₂.Certified z where
  entries := by intro i j;cases i <;> cases j <;> norm_num [Q,col₂]
  above := by
    rw [form_eq]
    norm_num [profileVec,form,col₂]
    linarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu),hl,hu]
  small := small₂
  large := by
    intro x hx h6
    have ha := psd₂ (x first) (x solo) (x last) (x early) (x late) (x full)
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
    norm_num [diag,col₂] at ha ⊢
    linarith only [ha,hL,hM,hR,h6,nonnegCounts hx first,nonnegCounts hx solo,
      nonnegCounts hx last,nonnegCounts hx early,nonnegCounts hx late,nonnegCounts hx full]
  cap_nn := by norm_num [col₂]
  size := by norm_num [weight,col₂]
  endpoint := by norm_num [weight,col₂,maxArea]

end Runner.Column
