import Orbit.StepSize

noncomputable section
open Finset
namespace Runner
namespace Graphs

structure Run (h J : ℕ) (I : Finset ℕ) where
  X : ℕ
  Y : ℕ
  point : ℕ → ℕ
  small : ∀ i ∈ I, point i < J
  inj : Set.InjOn point ↑I
  cop : Nat.Coprime X Y
  slope : 0 < Y
  high : ∀ i ∈ I, Thick h (X + point i * Y)

variable {S I : Finset ℕ} {b h J : ℕ} {d : ℤ}

lemma norm_inj (hb : 0 < b) {g : ℕ} {y p : ℕ → ℕ} {X Y : ℕ}
    (hi : ∀ i ∈ I, (↑(g*y i):ℤ) = d+i*b) (he : ∀ i ∈ I, y i = X+p i*Y) :
    Set.InjOn p ↑I := by
  intro i hi' j hj' h'
  have hy : y i = y j := by rw [he _ hi',he _ hj',h']
  have hw := hi i hi'
  rw [hy,hi j hj'] at hw
  exact Nat.cast_injective (R:=ℤ) (mul_right_cancel₀
    (by exact_mod_cast hb.ne' : (b:ℤ)≠0) (add_left_cancel hw.symm))

lemma normalized_run (H : ValGap h S) (hs : PosSet S) (hb : 0 < b)
    (he : (inAP (castSet S) J b d).Nonempty) :
    Nonempty (Run h J (inAP (castSet S) J b d)) := by
  let I := inAP (castSet S) J b d
  let v := fun i : ℕ => (d+i*b).toNat
  have hV (i) (hi : i ∈ I) : v i ∈ S ∧ (v i:ℤ)=d+i*b := by
    obtain ⟨n,hn,e⟩ := (hit_iff.mp hi).2
    simp only [v,← e,Int.toNat_natCast,hn,and_self]
  obtain ⟨g,y,hg,pr,hy⟩ := strip hs he (fun i hi => (hV i hi).1)
  have hv (i) (hi : i ∈ I) : (↑(g*y i):ℤ)=d+i*b := by
    rw [(hy i hi).2]; exact (hV i hi).2
  let j := I.min' he
  have hj : j ∈ I := min'_mem I he
  let p := fun i => (i-j)/red g b
  have eqn (i) (hi : i ∈ I) : y i = y j+p i*red b g :=
    shrink_step hg (difference (min'_le I i hi) (hv j hj) (hv i hi))
  refine ⟨y j,red b g,p,?_,norm_inj hb hv eqn,?_,red_pos hb g,?_⟩
  · intro i hi
    exact lt_of_le_of_lt ((Nat.div_le_self _ _).trans (Nat.sub_le ..)) (hit_iff.mp hi).1
  · apply Nat.coprime_iff_gcd_eq_one.mpr
    apply pr
    intro i hi
    rw [eqn i hi]
    exact dvd_add (Nat.gcd_dvd_left ..) (dvd_mul_of_dvd_right (Nat.gcd_dvd_right ..) _)
  · intro i hi
    rw [← eqn i hi]
    apply pr.thick hg (fun a ha => (hy a ha).1) H _ hi
    intro a ha
    rw [(hy a ha).2]
    exact (hV a ha).1

end Graphs
end Runner
