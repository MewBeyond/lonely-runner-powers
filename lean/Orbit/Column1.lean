import Orbit.Columns

noncomputable section
open Finset
namespace Runner.Column
open Mark

/- Successive exact squares for the range from 0 to 3. -/
set_option maxHeartbeats 2000000 in
lemma psd₁ (a b c d e f : ℝ) :
    0 ≤ col₁.form a b c d e f := by
  have h : col₁.form a b c d e f =
      (13716*a+5000*b+5000*c-27007*d+5000*e-27007*f)^2*(1/6858)+
      (161061197*b+10895000*c-31704289*d-71713039*e-110530141*f)^2*(2/552278844513)+
      (1880934128052*c+2491699368750*d-4415489552379*e-2412932103629*f)^2*(1/151472751071103199122)+
      (28403899884387*d-21133479890314*e+4923199777723*f)^2*(1/8904310777052627575587354)+
      (3336585587*e+2259384937*f)^2*(688649/189544085937673261060338)+
      (f)^2*(290470865876/10009756761) := by
    norm_num [form,col₁]
    ring
  rw [h]
  positivity

set_option maxHeartbeats 1000000 in
lemma certified₁ {z : ℝ} (hl : 0 ≤ z) (hu : z ≤ 3) : col₁.Certified z where
  entries := by intro i j;cases i <;> cases j <;> norm_num [Q,col₁]
  above := by
    rw [form_eq]
    norm_num [profileVec,form,col₁]
    linarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu),hl,hu]
  small := small₁
  large := by
    intro x hx h6
    have ha := psd₁ (x first) (x solo) (x last) (x early) (x late) (x full)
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
    norm_num [diag,col₁] at ha ⊢
    linarith only [ha,hL,hM,hR,h6,nonnegCounts hx first,nonnegCounts hx solo,
      nonnegCounts hx last,nonnegCounts hx early,nonnegCounts hx late,nonnegCounts hx full]
  cap_nn := by norm_num [col₁]
  size := by norm_num [weight,col₁]
  endpoint := by norm_num [weight,col₁,maxArea]

end Runner.Column
