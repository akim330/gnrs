import Proofs.Combinatorics.GNRSWidthShare

/-!
# The deterministic selected-slot lift

This is step 2 of the upward transition in §9.5. The choice of the
extension reads only the two pooled measures. For a frozen slot the
equality of every *other* returned slot is therefore pointwise, even
before taking conditional expectations. The total of the column
integrals is preserved for each fixed realization.
-/

noncomputable section
open scoped Classical
namespace GNRS.Width
open Assembly Finset

variable {V : Type*} {I : Type} {X Y : Set V} {s : Finset I}
  {A B C : I → Law V} {L M N : Law V} {x y : V} {i : I}

variable [Fintype V]

/-- Choose the extension as a function of the two pooled inputs
alone. Its arbitrary off-domain value is never used in a valid lift. -/
def extension (X : Set V) (L M : Law V) : Law V :=
  if h : L.Below M X then Classical.choose h.lift else M

theorem extension_spec (h : L.Below M X) :
    (extension X L M).AgreeOn L X ∧ (extension X L M).Below M Set.univ := by
  rw [extension, dite_eq_left h]
  exact Classical.choose_spec h.lift

/-- Lift the selected aggregate and split it by the incoming slot
traces. Unselected slots pass through literally unchanged. -/
def replace (X : Set V) (s : Finset I) (A B : I → Law V) (i : I) : Law V :=
  if i ∈ s then share X (extension X (pool s A) (pool s B)) (A i) else B i

theorem untouched (hi : i ∉ s) : replace X s A B i = B i := by
  rw [replace, ite_eq_right hi]

/-- Dependence on selected descendants only, for the selected outputs. -/
theorem replace_congr (same : ∀ j ∈ s, B j = C j) (hi : i ∈ s) :
    replace X s A B i = replace X s A C i := by
  rw [replace, replace, ite_eq_left hi, ite_eq_left hi, pool_congr same]

/-- Changes confined to a frozen slot cannot affect any other slot. -/
theorem replace_frozen (hi : i ∉ s) (same : ∀ j, j ≠ i → B j = C j) :
    ∀ j, j ≠ i → replace X s A B j = replace X s A C j := by
  intro j ne
  by_cases hj : j ∈ s
  · exact replace_congr (fun k hk => same k (fun e => hi (e ▸ hk))) hj
  · rw [untouched hj, untouched hj, same j ne]

omit [Fintype V] in
/-- The submodular inequality needed by the actual lift follows
from the inequality of the two prepared lists and preservation of
the outgoing station trace in each slot. -/
theorem incoming_below (compare : (pool s A).Below (pool s B) X)
    (desc : ∀ i, (C i).AgreeOn (B i) X) : (pool s A).Below (pool s C) X :=
  compare.trans (pool_agree (s := s) (fun i _ => (desc i).symm)).below

/-- The incoming station trace is now correct in every slot. -/
theorem replace_trace (h : (pool s A).Below (pool s B) X)
    (rest : ∀ i ∉ s, (B i).AgreeOn (A i) X) (i : I) :
    (replace X s A B i).AgreeOn (A i) X := by
  by_cases hi : i ∈ s
  · rw [replace, ite_eq_left hi]
    exact share_agree (extension_spec h).1 hi
  · rw [untouched hi]
    exact rest i hi

/-- The returned pooled measure is dominated on *all* vertices. -/
theorem replace_below (h : (pool s A).Below (pool s B) X) :
    (pool s (replace X s A B)).Below (pool s B) Set.univ := by
  have spec := extension_spec h
  have eq : pool s (replace X s A B) =
      pool s (fun i => share X (extension X (pool s A) (pool s B)) (A i)) :=
    pool_congr (fun i hi => by rw [replace, ite_eq_left hi])
  rw [eq]
  exact (share_pool spec.1).below.trans spec.2

/-- Every implication common to the old slots survives in each
new slot. This is simultaneous over all descendant recording bags. -/
theorem replace_rising (h : (pool s A).Below (pool s B) X)
    (rise : ∀ i, Rising (B i) x y) (i : I) : Rising (replace X s A B i) x y := by
  by_cases hi : i ∈ s
  · have all : Rising (pool s B) x y := pool_rising.mpr (fun j _ => rise j)
    exact pool_rising.mp (all.transfer (replace_below h) (Set.mem_univ x) (Set.mem_univ y))
      i hi
  · rw [untouched hi]
    exact rise i

theorem replace_selected (h : (pool s A).Below (pool s B) X) (x : V) :
    (∑ i ∈ s, (replace X s A B i).oneMass x) = ∑ i ∈ s, (B i).oneMass x := by
  rw [← pool_oneMass, ← pool_oneMass]
  exact (replace_below h).oneMass (Set.mem_univ x)

/-- Exact conservation, also when the selected set is empty. -/
theorem replace_total [Fintype I] (h : (pool s A).Below (pool s B) X) (x : V) :
    (∑ i, (replace X s A B i).oneMass x) = ∑ i, (B i).oneMass x := by
  rw [← sum_sdiff (subset_univ s), ← sum_sdiff (subset_univ s) (f := fun i => (B i).oneMass x),
    replace_selected h x]
  exact congrArg (· + ∑ i ∈ s, (B i).oneMass x)
    (sum_congr rfl fun i hi => by rw [untouched (mem_sdiff.mp hi).2])

#print axioms extension_spec
#print axioms untouched
#print axioms replace_congr
#print axioms replace_frozen
#print axioms incoming_below
#print axioms replace_trace
#print axioms replace_below
#print axioms replace_rising
#print axioms replace_selected
#print axioms replace_total

end GNRS.Width
