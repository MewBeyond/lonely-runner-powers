import Orbit.Moving

noncomputable section
open Finset
namespace Runner
/-- A choice of at most one label at each original center. -/
structure Layout (D : ℕ) (S : Finset ℕ) (k M : ℝ) (f : Panel) (I : Schedule) : Prop where
  labels : ∀ v ∈ S, Labels D v (f v)
  fit : FitsAll S k M I
  binary : ∀ i ∈ slots S, light f i = 0 ∨ light f i = 1
  unique : ∀ i ∈ slots S, ∀ j ∈ slots S, light f i = 1 → light f j = 1 →
    center i = center j → i = j

def targetMass (S : Finset ℕ) (f : Panel) (I : Schedule) (T : ℝ) (i : Mark) :=
  totalMass S f (patchAt I i T)

def BoundsRow (S : Finset ℕ) (η T : ℝ) (F G : Row) :=
  ∀ i ∈ slots S, ∀ p : Sample, p.1 ∈ Set.Ioo T (stopAt η T) →
    0 ≤ F i p ∧ F i p ≤ G i p

variable {D : ℕ} {S : Finset ℕ} {f : Panel} {I K : Schedule}
    {k M η T : ℝ} {F G F' G' : Row}

lemma Layout.light_nn (L : Layout D S k M f I) {z : Slot} (h : z ∈ slots S) :
    0 ≤ light f z := (L.labels _ (mem_slots.mp h).1).lo _

lemma Layout.mass_nn (L : Layout D S k M f I) (K : Schedule) :
    0 ≤ totalMass S f K := by
  rw [totalMass_eq]
  exact sum_nonneg fun _ g => mul_nonneg (L.light_nn g) (Tile.len_nn _)

lemma Layout.mass_sub (L : Layout D S k M f I) (h : ∀ v, (I v).Inside (K v)) :
    totalMass S f K ≤ totalMass S f I := by
  rw [totalMass_eq,totalMass_eq]
  exact sum_le_sum fun z g => mul_le_mul_of_nonneg_left (h _).len_le (L.light_nn g)

lemma Layout.target_le (L : Layout D S k M f I) (i : Mark) (T : ℝ) :
    targetMass S f I T i ≤ totalMass S f I :=
  L.mass_sub fun v => (I v).patch_inside T i

lemma Layout.upper_le (L : Layout D S k M f I) (h : 0 ≤ η) (i : Mark) (T : ℝ) :
    totalMass S f (envelope I i η T) ≤ totalMass S f I :=
  L.mass_sub fun v => Tile.expand_inside ((I v).patch_inside T i) (mul_nonneg h (I v).len_nn)

lemma Layout.upper_error (L : Layout D S k M f I) (h : 0 ≤ η) (i : Mark) (T : ℝ) :
    totalMass S f (envelope I i η T) ≤ targetMass S f I T i + 2*η*totalMass S f I := by
  unfold targetMass
  rw [totalMass_eq,totalMass_eq,totalMass_eq,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun z g => ?_
  have h1 := Tile.expand_width (I z.1) ((I z.1).patch T i) (mul_nonneg h (I z.1).len_nn)
  unfold envelope patchAt
  linarith only [mul_le_mul_of_nonneg_left h1 (L.light_nn g)]

lemma Layout.lower_error (L : Layout D S k M f I) (i : Mark) (η T : ℝ) :
    targetMass S f I T i ≤ totalMass S f (kernelTile I i η T) + 2*η*totalMass S f I := by
  unfold targetMass
  rw [totalMass_eq,totalMass_eq,totalMass_eq,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun z g => ?_
  have h1 := Tile.contract_width ((I z.1).patch T i) (η*(I z.1).len)
  unfold kernelTile patchAt
  linarith only [mul_le_mul_of_nonneg_left h1 (L.light_nn g)]

lemma Layout.upper (L : Layout D S k M f I) (H : Step η T) (i : Mark) :
    BoundsRow S η T (moving f I i) (flash f (envelope I i η T) (markTime i)) := by
  intro z hz p hp
  obtain ⟨u,v⟩ := (I z.1).patch_close H ⟨hp.1.le,hp.2.le⟩ i
  exact ⟨mul_nonneg (L.light_nn hz) (Tile.test_nn _ _),
    mul_le_mul_of_nonneg_left ((Tile.expand_covers ((I z.1).patch_inside p.1 i) u v).test _)
      (L.light_nn hz)⟩

lemma Layout.lower (L : Layout D S k M f I) (H : Step η T) (i : Mark) :
    BoundsRow S η T (flash f (kernelTile I i η T) (markTime i)) (moving f I i) := by
  intro z hz p hp
  obtain ⟨u,v⟩ := (I z.1).patch_close H ⟨hp.1.le,hp.2.le⟩ i
  exact ⟨mul_nonneg (L.light_nn hz) (Tile.test_nn _ _),
    mul_le_mul_of_nonneg_left (Tile.contract_covered u v _) (L.light_nn hz)⟩

lemma BoundsRow.mean (h : BoundsRow S η T F G) (H : Step η T)
    (r : Readable S F) (q : Readable S G) :
    scan η T (single S F) ≤ scan η T (single S G) :=
  H.mono r.single_tame q.single_tame fun p hp _ => sum_le_sum fun _ hi => (h _ hi p hp).2

lemma BoundsRow.pair (h : BoundsRow S η T F G) (h' : BoundsRow S η T F' G') (H : Step η T)
    (r : Readable S F) (q : Readable S G) (r' : Readable S F') (q' : Readable S G') :
    scan η T (distinctProd S F F') ≤ scan η T (distinctProd S G G') := by
  refine H.mono (r.distinct_tame r') (q.distinct_tame q') fun p hp _ =>
    sum_le_sum fun i hi => sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_ (bit_nn _)
  obtain ⟨a,b⟩ := h i hi p hp
  obtain ⟨a',b'⟩ := h' j hj p hp
  exact mul_le_mul b b' a' (a.trans b)

lemma moving_mean {Z e : ℝ} (U : Setup D S k M η T Z e)
    (L : Layout D S k M f I) (i : Mark) :
    |scan η T (single S (moving f I i))-targetMass S f I T i| ≤ 2*η*totalMass S f I := by
  have H := U.aux
  have r := moving_readable S f I i
  have hu := (L.upper H i).mean H r (flash_readable S f _ _)
  have hl := (L.lower H i).mean H (flash_readable S f _ _) r
  rw [flash_single H ((L.fit.outer H.ep.le i T).len_le U.hs U.mpos U.hk)] at hu
  rw [flash_single H ((L.fit.inner H.ep.le i T).len_le U.hs U.mpos U.hk)] at hl
  rw [abs_le]
  constructor <;> linarith only [hu,hl,L.lower_error i η T,L.upper_error H.ep.le i T]

end Runner
