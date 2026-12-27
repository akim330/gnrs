import Proofs.Combinatorics.GNRSWidthBucket

/-!
# Resampling a slot on station intervals

Choose one fresh row independently in every positive station
pattern and use that row on the full pattern. This preserves the
station trace exactly and preserves every test integral on the
whole space in expectation. All previous implications survive
outcome by outcome.
-/

noncomputable section
open scoped Classical
namespace GNRS.Width
open Assembly Finset

variable {V : Type*} (L : Law V) (X : Set V)

namespace Bucket

/-- A choice of rows, each drawn in the required station pattern. -/
def Good (z : Key L X → L.Ω) : Prop := ∀ k, z k ∈ rows L X k

/-- Copy one entire descendant row to the corresponding interval. -/
def copy (z : Key L X → L.Ω) : Law V where
  Ω := Key L X
  finite := inferInstance
  w := mass L X
  pos k := (pos L X k).le
  bit k := L.bit (z k)

/-- Independent choices before the deterministic copying step. -/
def choices : Trial (Key L X → L.Ω) := Trial.independent (draw L X)

theorem good : (choices L X).All (Good L X) := by
  intro z k
  exact (z k).property

/-- The resampled slot. -/
def resample : Trial (Law V) := (choices L X).map (copy L X)

variable {L X} {z : Key L X → L.Ω} {x y : V} {Y : Set V}

theorem Good.hit (h : Good L X z) (k : Key L X) : 0 < L.w (z k) :=
  ((mem _ _ _ _).mp (h k)).1

theorem Good.trace (h : Good L X z) : (copy L X z).AgreeOn L X := by
  intro F hf
  change (∑ k, mass L X k * F (L.bit (z k))) = ∑ i, L.w i * F (L.bit i)
  rw [← grouped L X (fun i => F (L.bit i))]
  apply sum_congr rfl
  intro k _
  rw [mass, sum_mul]
  apply sum_congr rfl
  intro i hi
  rw [hf _ _ (same L X (h k) hi)]

theorem Good.rising (h : Good L X z) (rise : Rising L x y) : Rising (copy L X z) x y :=
  fun k _ => rise (z k) (h.hit k)

theorem Good.chain (h : Good L X z) (chain : Chain L Y) : Chain (copy L X z) Y :=
  fun _ hx _ hy => (chain _ hx _ hy).imp h.rising h.rising

/-- There is at most one surviving row above a given station pattern. -/
theorem Good.unique (h : Good L X z) (i j : (copy L X z).Ω)
    (eq : Set.EqOn ((copy L X z).bit i) ((copy L X z).bit j) X) : i = j := by
  apply Subtype.ext
  exact (((mem _ _ _ _).mp (h i)).2.symm.trans ((tag_eq _ _ _ _).mpr eq)).trans
    ((mem _ _ _ _).mp (h j)).2

variable (L X)

/-- Every linear test of the row law is unchanged in expectation. -/
theorem expected (F : (V → Bool) → ℝ) :
    (resample L X).E (fun N => N.integral F) = L.integral F := by
  rw [resample, Trial.map_E]
  change (choices L X).E (fun z => ∑ k : Key L X, mass L X k * F (L.bit (z k))) =
    ∑ i, L.w i * F (L.bit i)
  rw [Trial.sum (choices L X) univ (fun k z => mass L X k * F (L.bit (z k))),
    ← grouped L X (fun i => F (L.bit i))]
  apply sum_congr rfl
  intro k _
  rw [Trial.smul, choices, Trial.marginal _ k (fun i => F (L.bit i))]
  exact draw_integral L X k _

theorem expected_one (x : V) :
    (resample L X).E (fun N => N.oneMass x) = L.oneMass x := by
  simpa [Law.integral, Law.oneMass, mul_ite] using
    expected L X (fun b => if b x then 1 else 0)

/-- Use any consequence of the row-wise copying property. -/
theorem resample_all {p : Law V → Prop} (h : ∀ z, Good L X z → p (copy L X z)) :
    (resample L X).All p := fun j => h _ (good L X j)

#print axioms good
#print axioms Good.hit
#print axioms Good.trace
#print axioms Good.rising
#print axioms Good.chain
#print axioms Good.unique
#print axioms expected
#print axioms expected_one
#print axioms resample_all

end Bucket
end GNRS.Width
