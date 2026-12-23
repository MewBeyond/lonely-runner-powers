import Orbit.Rescaled

noncomputable section
open Finset
namespace Runner
namespace Trio
namespace World
variable {A : World} {i j d : ℕ}

lemma lit_scaled (hi : i ∈ A.S) (hd : 0 < d) (he : d ∣ i) (s : ℝ) :
    Local (2*((i/d:ℕ):ℝ)) (fun x => A.lit s i (x/d)) := by
  have h (b : Bool) (_ : b ∈ univ) :
      Local ((i/d:ℕ):ℝ) (fun x => A.view s b i (x/d)) := by
    simpa using scaled_local hi hd (show 0 < 1 by decide) (by simpa) s b
  have g : Listens (fun (x : ℝ) => A.lit s i (x/d)) univ
      (fun (b : Bool) x => A.view s b i (x/d)) := by
    intro x y hg
    exact congrArg bit (propext (awake_congr fun b => hit_congr (hg b (mem_univ _))))
  have h1 := Local.compose (I:=univ) (A:=fun _ => ((i/d:ℕ):ℝ))
    (G:=fun b x => A.view s b i (x/d)) h (fun _ => bit_cases _) g
  rw [sum_const,card_univ,Fintype.card_bool,nsmul_eq_mul,Nat.cast_ofNat] at h1
  exact h1

lemma lit_clocked (hi : i ∈ A.S) (s : ℝ) : Clocked i 2 (A.lit s i) := by
  have hp := A.speeds _ hi
  have h := lit_scaled hi hp (dvd_refl _) s
  rw [Nat.div_self hp,Nat.cast_one,mul_one] at h
  refine ⟨_,h,?_⟩
  funext t
  change A.lit s i t = A.lit s i (i*t/i)
  rw [mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hp.ne')]

lemma lit_ok (hi : i ∈ A.S) (s : ℝ) : Tame (A.lit s i) := (lit_clocked hi s).ok

lemma conflict_clocked (hi : i ∈ A.S) (hj : j ∈ A.between i) (s : ℝ) :
    Clocked (i.gcd j) (4*A.R) (fun x => A.lit s i x * A.lit s j x) := by
  have hg := Nat.gcd_pos_of_pos_left j (A.speeds _ hi)
  have hu := between_iff.mp hj
  have h1 := lit_scaled hi hg (Nat.gcd_dvd_left ..) s
  have h2 := lit_scaled hu.1 hg (Nat.gcd_dvd_right ..) s
  have h : 2*((i/i.gcd j:ℕ):ℝ)+2*((j/i.gcd j:ℕ):ℝ) ≤ 4*A.R := by
    have g1 : (red i j:ℝ) ≤ A.R := le_trans (Nat.cast_le.mpr (le_max_left ..)) hu.2.2.2
    have g2 : (red j i:ℝ) ≤ A.R := le_trans (Nat.cast_le.mpr (le_max_right ..)) hu.2.2.2
    rw [red] at g1
    rw [red,Nat.gcd_comm] at g2
    linarith
  refine ⟨_,(h1.product h2).looser h,?_⟩
  funext x
  simp only [clock,mul_div_cancel_left₀ _ (show (i.gcd j:ℝ) ≠ 0 from Nat.cast_ne_zero.mpr hg.ne')]

lemma lit_mass (hi : i ∈ A.S) (s : ℝ) :
    mean (A.lit s i) ≤ 2*level/A.k :=
  ((read (lit_ok hi s)).le ((read (view_ok A s false i)).add (read (view_ok A s true i)))
      (A.lit_le s i)).trans ((add_le_add (view_mass hi s false) (view_mass hi s true)).trans_eq
      (by ring))

lemma mark_mass (hi : i ∈ A.S) (s : ℝ) (a : Hue) :
    mean (A.marked s i a) ≤ 2*level/A.k :=
  ((read (marked_ok hi s a)).le (read (lit_ok hi s)) (A.mark_mass_le s i a)).trans (lit_mass hi s)

end World
end Trio
end Runner
