import Orbit.LayoutBound

noncomputable section
open Finset
namespace Runner

def onGrid (c : ℕ → ℝ) (v : ℕ) (x : ℝ) := ∃ n : ℤ, (v:ℝ)*x-c v = n
def slowest (S : Finset ℕ) (c : ℕ → ℝ) (v : ℕ) (x : ℝ) :=
  onGrid c v x ∧ ∀ u ∈ S, onGrid c u x → v ≤ u
def selector (D : ℕ) (S : Finset ℕ) (c : ℕ → ℝ) : Panel :=
  fun q i => bit (slowest S c (q/D) (site q i))

variable {D v u q i j t : ℕ} {S : Finset ℕ} {c : ℕ → ℝ} {x : ℝ}

lemma onGrid.node (hv : 0 < v) :
    onGrid c v x ↔ ∃ n : ℤ, x = Runner.node c v n := by
  constructor
  · rintro ⟨n,h⟩
    exact ⟨n,(eq_div_iff (by positivity : (v:ℝ) ≠ 0)).mpr (by linarith)⟩
  rintro ⟨n,rfl⟩
  exact ⟨n,node_eq hv ..⟩

lemma onGrid.period (c : ℕ → ℝ) (v : ℕ) (x : ℝ) (m : ℤ) :
    onGrid c v (x+m) ↔ onGrid c v x := by
  constructor
  · rintro ⟨n,h⟩
    exact ⟨n-v*m,by push_cast;linarith⟩
  rintro ⟨n,h⟩
  exact ⟨n+v*m,by push_cast;linarith⟩

lemma onGrid.congr (hq : 0 < q) (h : i ≡ j [MOD q]) (c : ℕ → ℝ) (v : ℕ) :
    onGrid c v (site q i) ↔ onGrid c v (site q j) := by
  obtain ⟨m,hm⟩ := h.dvd
  have H : site q j = site q i + m := by
    have e := congrArg (Int.cast (R:=ℝ)) hm
    push_cast at e
    unfold site
    field_simp
    linarith
  rw [H,period]

lemma Lattice.perm (hc : Lattice D S c) (hv : v ∈ S)
    (hq : 0 < q) (hd : D ∣ q) (ht : q.Coprime (rotor D t)) (i : ℕ) :
    onGrid c v (site q (rotor D t*i)) ↔ onGrid c v (site q i) := by
  obtain ⟨m,hm⟩ := hc v hv
  let r := rotor D t
  let x := site q i
  have hr : (r:ℝ) = 1+D*(t:ℝ) := by simp [r,rotor]
  have hx : site q (rotor D t*i) = r*x := by simp [site,x,r,mul_div_assoc]
  have he : (v:ℝ)*(r*x)-c v = (r:ℝ)*(v*x-c v)+t*m := by
    rw [hr,← hm];ring
  rw [hx]
  constructor
  · rintro ⟨n,hn⟩
    obtain ⟨j,hj⟩ := hd
    have hq' : (q:ℝ) = D*(j:ℝ) := by exact_mod_cast hj
    obtain ⟨a,b,hg⟩ := ht.isCoprime
    have hg' : (a:ℝ)*q+b*r = 1 := by exact_mod_cast hg
    have H : (q:ℝ)*(v*x-c v) = v*(i:ℝ)-j*m := by
      have eg : (q:ℝ)*x = i := by unfold x site;field_simp
      linear_combination (v:ℝ)*eg - c v*hq' - (j:ℝ)*hm
    refine ⟨a*(v*i-j*m)+b*(n-t*m),?_⟩
    push_cast
    change (v:ℝ)*x-c v = _
    linear_combination -(v*x-c v)*hg' + (a:ℝ)*H + (b:ℝ)*(hn-he)
  rintro ⟨n,hn⟩
  refine ⟨r*n+t*m,?_⟩
  rw [he,hn]
  push_cast
  rfl

lemma slowest.congr {y : ℝ} (hv : v ∈ S)
    (h : ∀ u ∈ S, onGrid c u x ↔ onGrid c u y) :
    slowest S c v x ↔ slowest S c v y := by
  refine and_congr (h _ hv) (forall_congr' (fun u => forall_congr' fun hu => ?_))
  exact imp_congr_left (h u hu)

lemma selector_eq (hd : 0 < D) (S : Finset ℕ) (c : ℕ → ℝ) (v i : ℕ) :
    selector D S c (D*v) i = bit (slowest S c v (site (D*v) i)) := by
  rw [selector,Nat.mul_div_cancel_left _ hd]

lemma Lattice.labels (hc : Lattice D S c) (hs : PosSet S) (hd : 0 < D) (hv : v ∈ S) :
    Labels D (D*v) (selector D S c (D*v)) where
  congr i j h := by
    rw [selector_eq hd,selector_eq hd]
    exact congrArg bit (propext (slowest.congr hv (fun w _ =>
      onGrid.congr (Nat.mul_pos hd (hs v hv)) h c w)))
  perm t ht i := by
    rw [selector_eq hd,selector_eq hd]
    exact congrArg bit (propext (slowest.congr hv (fun w hw =>
      hc.perm hw (Nat.mul_pos hd (hs v hv)) (dvd_mul_right ..) ht i)))
  lo _ := bit_nn _
  hi _ := bit_le _

lemma Lattice.budget (hc : Lattice D S c) (hs : PosSet S) (hd : 0 < D) (hv : v ∈ S) :
    ∑ i ∈ range (D*v), selector D S c (D*v) i ≤ (v:ℝ) := by
  obtain ⟨m,hm⟩ := hc v hv
  obtain ⟨t,-,ht⟩ := residue_exists hd (Nat.coprime_one_right D) (-m)
  have hg := sum_residue hd (dvd_mul_right D v) t
  rw [Nat.cast_mul,mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hd.ne')] at hg
  refine le_trans (sum_le_sum (s:=range (D*v)) ?_) hg.le
  intro i _
  rw [selector_eq hd]
  by_cases h : slowest S c v (site (D*v) i)
  · obtain ⟨n,hn⟩ := h.1
    have h1 : (D:ℝ)*(v*site (D*v) i) = i := by
      have := hs v hv
      unfold site
      push_cast
      field_simp
    have h2 : meets D 1 (-m) i := by
      refine ⟨n,?_⟩
      apply Int.cast_injective (α:=ℝ)
      push_cast
      linarith only [h1,hm,congrArg ((D:ℝ)*·) hn]
    rw [bit_on ((ht i).mp h2)]
    exact bit_le _
  rw [bit_off h]
  exact bit_nn _
end Runner
