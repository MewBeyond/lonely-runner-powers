import Orbit.GridMean

noncomputable section
open Finset
namespace Runner
namespace Trio
variable {F G : Signal} {C D : ℝ} {v w n d : ℕ}

lemma mesh_congr (h : Function.Periodic F 1) (hd : 0 < d)
    (x : ℝ) (i j : ℕ) (e : i ≡ j [MOD d]) : F (mesh x d i) = F (mesh x d j) := by
  obtain ⟨m,hm⟩ := e.dvd
  have hw := congrArg (Int.cast (R:=ℝ)) hm
  push_cast at hw
  have h1 : mesh x d j = mesh x d i + m := by
    unfold mesh
    field_simp
    linarith
  rw [h1,shift_int h]

lemma grid_translate (hp : Function.Periodic F 1) (hg : Function.Periodic G 1)
    (hv : 0 < v) (hw : 0 < w) (x : ℝ) :
    ∑ i ∈ range (red w v), clock v F (mesh x w i)*clock w G (mesh x w i) =
      gridSum (red w v) F (v*x) * clock w G x := by
  let d := red w v
  let b := red v w
  have hd : 0 < d := red_pos hw _
  have h1 (i : ℕ) :
      clock v F (mesh x w i)*clock w G (mesh x w i) =
        F (mesh (v*x) d (b*i))*clock w G x := by
    have e : (d:ℝ)*v=(b:ℝ)*w := by exact_mod_cast red_cross w v
    have h2 : v*mesh x w i = mesh (v*x) d (b*i) := by
      unfold mesh
      push_cast
      rw [mul_add,← mul_div_assoc,add_right_inj,div_eq_div_iff (by positivity) (by positivity)]
      linarith only [congrArg (·*(i:ℝ)) e]
    have h3 : w*mesh x w i = w*x+(i:ℝ) := by
      rw [mesh,mul_add,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hw.ne')]
    unfold clock
    rw [h2,h3]
    exact congrArg (_ * ·) (by simpa using hg.nat_mul i (w*x))
  have he := sum_mult_index (fun i => F (mesh (v*x) d i)) d
    (mesh_congr hp hd _) (red_cop hv w).symm
  simp_rw [h1]
  rw [← sum_mul]
  exact congrArg (· * _) he

lemma Local.clock_ok (h : Local C F) (v : ℕ) : Tame (clock v F) :=
  h.ok.comp (u:=fun t => v*t) (by fun_prop)

lemma grid_correlate (h : Local C F) (g : Local D G) (hv : 0 < v) (hw : 0 < w) :
    Reads (fun x => gridSum (red w v) F (v*x) * clock w G x)
      (red w v * correlate (clock v F) (clock w G)) := by
  let H := fun t => clock v F t * clock w G t
  have hp : Function.Periodic H 1 := (clock_per h.per _).mul (clock_per g.per _)
  have hr : Reads H (correlate (clock v F) (clock w G)) :=
    read ((h.clock_ok v).mul (g.clock_ok w))
  have hi (i : ℕ) (_ : i ∈ range (red w v)) :
      Reads (fun x => H (mesh x w i)) (correlate (clock v F) (clock w G)) :=
    hr.translate hp _
  have hu := Reads.sum (F:=fun i x => H (mesh x w i))
    (a:=fun _ => correlate (clock v F) (clock w G)) hi
  rw [sum_const,card_range,nsmul_eq_mul] at hu
  exact hu.change (grid_translate h.per g.per hv hw)

lemma grid_covariance (h : Local C F) (g : Local D G) (hv : 0 < v) (hw : 0 < w) :
    |correlate (clock v F) (clock w G) - mean F * mean G| ≤
      24*C*mean G / red w v := by
  have ht := grid_correlate h g hv hw
  have hu := (read g.ok).clock g.per hw
  have ha := ht.le (hu.scale (red w v * mean F + 24*C)) fun x =>
    mul_le_mul_of_nonneg_right (by linarith only [(abs_le.mp
      (h.grid_error (red_pos hw v) (v*x))).2]) (g.nn _)
  have hb := (hu.scale (red w v * mean F - 24*C)).le ht fun x =>
    mul_le_mul_of_nonneg_right (by linarith only [(abs_le.mp
      (h.grid_error (red_pos hw v) (v*x))).1]) (g.nn _)
  rw [le_div_iff₀ (Nat.cast_pos.mpr (red_pos hw v)),←
    abs_of_pos (Nat.cast_pos.mpr (red_pos hw v) : (0:ℝ) < _),← abs_mul,abs_le]
  constructor <;> linarith only [ha,hb]

end Trio
end Runner
