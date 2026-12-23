import Orbit.DivisorGrowth

noncomputable section
open Finset
namespace Runner
variable {v b N i j d t : ℕ}

lemma red_project (hv : 0 < v) (hb : 0 < b) (i : ℕ) :
    red v i = red (red (v*b) i) b := by
  have h (u : ℕ) : red v i ∣ u ↔ red (red (v*b) i) b ∣ u := by
    rw [← order_spec (red_pos (mul_pos hv hb) i),← order_spec hv,
      ← order_spec (mul_pos hv hb),mul_left_comm i b u,
      mul_comm v b]
    exact ⟨fun h => mul_dvd_mul_left b h,Nat.dvd_of_mul_dvd_mul_left hb⟩
  exact Nat.dvd_antisymm ((h _).mpr dvd_rfl) ((h _).mp dvd_rfl)

lemma projection_period (hv : 0 < v) (hb : 0 < b)
    (hi : (red (v*b) i).gcd b = t) (hj : (red (v*b) j).gcd b = t)
    (he : i ≡ j [MOD v]) : i ≡ j [MOD v*b/t] := by
  let d := red (v*b) i
  have hd : d = red (v*b) j := by
    have e := order_congr hv he
    rw [red_project hv hb,red_project hv hb] at e
    exact (red_mul (red (v*b) i) b).symm.trans
      (by rw [e,hi,← hj,red_mul])
  have aux (x y : ℕ) (hx : red (v*b) x = d) (hy : red (v*b) y = d)
      (h : x ≡ y [MOD v]) (g : x ≤ y) : x ≡ y [MOD v*b/t] := by
    obtain ⟨z,hz⟩ := (Nat.modEq_iff_dvd' g).mp h
    have e1 := (order_spec (mul_pos hv hb) x d).mpr (dvd_of_eq hx)
    have e2 := (order_spec (mul_pos hv hb) y d).mpr (dvd_of_eq hy)
    have e3 := Nat.dvd_sub e2 e1
    rw [← Nat.sub_mul,hz,mul_assoc] at e3
    have h1 : b ∣ d*z := by
      rw [mul_comm d]
      exact Nat.dvd_of_mul_dvd_mul_left hv e3
    have ht : t ∣ b := hi ▸ Nat.gcd_dvd_right (red (v*b) i) b
    rw [Nat.modEq_iff_dvd' g,hz,Nat.mul_div_assoc _ ht]
    apply mul_dvd_mul_left
    rw [← hi,Nat.gcd_comm]
    exact (order_spec hb _ _).mp h1
  rcases le_total i j with h|h
  · exact aux i j rfl hd.symm he h
  exact (aux j i hd.symm rfl he.symm h).symm

lemma projection_size (hv : 0 < v) (hb : 0 < b) (ht : t ∣ b) (u : ℕ) :
    #((range (v*b)).filter (fun i => i%v=u ∧ (red (v*b) i).gcd b=t)) ≤ t := by
  have hd : t ∣ v*b := dvd_mul_of_dvd_right ht _
  have hp := Nat.div_pos (Nat.le_of_dvd (mul_pos hv hb) hd)
    (Nat.pos_of_dvd_of_pos hd (mul_pos hv hb))
  conv_rhs => rw [← card_range t]
  refine card_le_card_of_injOn (fun i => i / (v*b/t)) ?_ ?_
  · intro i hi
    rw [mem_coe,mem_range,Nat.div_lt_iff_lt_mul hp,Nat.mul_div_cancel' hd]
    exact mem_range.mp (mem_filter.mp hi).1
  intro i hi j hj he
  obtain ⟨-,g,h⟩ := mem_filter.mp hi
  obtain ⟨-,g',h'⟩ := mem_filter.mp hj
  dsimp only at he
  have hm := projection_period hv hb h h' (show i ≡ j [MOD v] from g.trans g'.symm)
  exact (Nat.mod_add_div i _).symm.trans (by rw [show i%(v*b/t) = j%(v*b/t) from hm,he,Nat.mod_add_div])

end Runner
