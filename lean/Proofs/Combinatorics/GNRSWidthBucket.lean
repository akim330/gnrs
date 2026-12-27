import Proofs.Combinatorics.GNRSWidthIndependent

/-!
# Positive station patterns

For a law on arbitrary vertices the sample indices are small.
Use a finite set of row indices as the name of a station pattern,
so the pattern type stays small too. Ignore all classes of zero
total mass. On a threshold chain the remaining classes are exactly
the open intervals between successive station levels.
-/

noncomputable section
open scoped Classical
namespace GNRS.Width
open Assembly Finset

variable {V : Type*} (L : Law V) (X : Set V)

namespace Bucket

/-- Rows carrying nonzero weight. -/
def live : Finset L.Ω := univ.filter (fun i => 0 < L.w i)

/-- Name a station pattern by its fiber among all rows. -/
def tag (i : L.Ω) : Finset L.Ω := univ.filter (fun j => Set.EqOn (L.bit j) (L.bit i) X)

/-- Retain only patterns with a positive row. -/
def labels : Finset (Finset L.Ω) := (live L).image (tag L X)

abbrev Key : Type := labels L X

/-- Positive rows in one station pattern. -/
def rows (k : Key L X) : Finset L.Ω :=
  (live L).filter fun i => tag L X i = k.val

/-- The weight of the pattern, equal to its interval length in a sweep. -/
def mass (k : Key L X) : ℝ := ∑ i ∈ rows L X k, L.w i

theorem tag_eq (i j : L.Ω) : tag L X i = tag L X j ↔ Set.EqOn (L.bit i) (L.bit j) X := by
  constructor
  · intro eq
    have hi : i ∈ tag L X i := mem_filter.mpr ⟨mem_univ _, fun _ _ => rfl⟩
    rw [eq] at hi
    exact (mem_filter.mp hi).2
  · intro same
    ext a
    simp only [tag, mem_filter, mem_univ, true_and]
    exact ⟨fun h => h.trans same, fun h => h.trans same.symm⟩

theorem mem (k : Key L X) (i : L.Ω) :
    i ∈ rows L X k ↔ 0 < L.w i ∧ tag L X i = k.val := by
  simp [rows, live]

theorem nonempty (k : Key L X) : (rows L X k).Nonempty := by
  obtain ⟨i, hi, eq⟩ := mem_image.mp k.property
  exact ⟨i, mem_filter.mpr ⟨hi, eq⟩⟩

theorem pos (k : Key L X) : 0 < mass L X k :=
  sum_pos (fun i hi => ((mem L X k i).mp hi).1) (nonempty L X k)

theorem same {k : Key L X} {i j : L.Ω} (hi : i ∈ rows L X k) (hj : j ∈ rows L X k) :
    Set.EqOn (L.bit i) (L.bit j) X :=
  (tag_eq L X i j).mp (((mem L X k i).mp hi).2.trans ((mem L X k j).mp hj).2.symm)

/-- Group the original integral by the positive patterns. -/
theorem grouped (f : L.Ω → ℝ) :
    (∑ k : Key L X, ∑ i ∈ rows L X k, L.w i * f i) = ∑ i, L.w i * f i := by
  let g := fun t => ∑ i ∈ (live L).filter (fun i => tag L X i = t), L.w i * f i
  have maps : Set.MapsTo (tag L X) (live L) (labels L X) :=
    fun _ h => mem_image_of_mem _ h
  change (∑ k : Key L X, g k.val) = _
  rw [sum_coe_sort (labels L X) g]
  unfold g
  rw [sum_fiberwise_of_maps_to maps]
  apply sum_subset (subset_univ _)
  intro i hi out
  have e : L.w i = 0 :=
    (le_of_not_gt (fun h => out (mem_filter.mpr ⟨hi, h⟩))).antisymm (L.pos _)
  simp [e]

/-- The law of a row conditioned on one positive station pattern. -/
def draw (k : Key L X) : Trial L.Ω where
  Ω := rows L X k
  finite := inferInstance
  w i := L.w i.val / mass L X k
  pos i := div_pos (((mem L X k i.val).mp i.property).1) (pos _ _ _)
  total := by
    rw [← sum_div, sum_coe_sort (rows L X k) L.w]
    exact div_self (pos L X k).ne'
  val i := i.val

theorem draw_integral (k : Key L X) (f : L.Ω → ℝ) :
    mass L X k * (draw L X k).E f = ∑ i ∈ rows L X k, L.w i * f i := by
  change mass L X k *
    (∑ i : rows L X k, L.w i.val / mass L X k * f i.val) = _
  rw [← sum_coe_sort (rows L X k) (fun i => L.w i * f i), mul_sum]
  apply sum_congr rfl
  intro i _
  rw [← mul_assoc, mul_div_cancel₀ _ (pos L X k).ne']

#print axioms tag_eq
#print axioms mem
#print axioms nonempty
#print axioms pos
#print axioms same
#print axioms grouped
#print axioms draw
#print axioms draw_integral

end Bucket
end GNRS.Width
