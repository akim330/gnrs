import Proofs.Combinatorics.GNRSRadialLaw
import Mathlib.MeasureTheory.Measure.Real

/-!
# From measured components to a finite law

In §3.2 of `Papers/gnrs-article.tex` a label in system A can give many
rows. Its active components are disjoint. Thus at a fixed vertex x only
one of those rows can contribute to any directed loss from x. This
remains true when the missing vertex depends on the label.

We use Mathlib's `measureReal_biUnion_finset` only on subsets of a
finite-measure event. The label space itself may have infinite measure.
The final indices are in Type 0 even when the vertex universe is larger.
-/

noncomputable section
open scoped Classical
namespace GNRS.Column
open MeasureTheory Assembly Finset

/-- A symmetric transitive relation specifies a partition of the active
vertices at each label. In system B all active vertices are related. -/
structure System (V Ω : Type*) [MeasurableSpace Ω] where
  /-- Measure of labels for one execution of one system. -/
  μ : Measure Ω
  /-- Joint activity in a common component. -/
  rel : Ω → V → V → Prop
  /-- Component membership is measurable for each pair. -/
  meas : ∀ x y, MeasurableSet {ω | rel ω x y}
  /-- Related vertices belong to one another's row. -/
  symm : ∀ {ω x y}, rel ω x y → rel ω y x
  /-- Each component is a single equivalence class of active vertices. -/
  trans : ∀ {ω x y z}, rel ω x y → rel ω y z → rel ω x z

namespace System
variable {V Ω : Type*} [MeasurableSpace Ω] (A : System V Ω)

/-- The diagonal detects unrefined activity. -/
def active (ω : Ω) (x : V) : Prop := A.rel ω x x

/-- The component through x, empty when x is inactive. -/
def row (ω : Ω) (x y : V) : Bool := decide (A.rel ω x y)

@[simp] lemma row_true {ω : Ω} {x y : V} :
    A.row ω x y = true ↔ A.rel ω x y := decide_eq_true_iff

@[simp] lemma row_false {ω : Ω} {x y : V} :
    A.row ω x y = false ↔ ¬ A.rel ω x y := decide_eq_false_iff_not

lemma row_eq {ω : Ω} {x y : V} (h : A.rel ω x y) :
    A.row ω x = A.row ω y := by
  funext z
  simp only [row, decide_eq_decide]
  exact ⟨A.trans (A.symm h), A.trans h⟩

/-- Keep an occurrence of a component only once, independently of
which of its vertices was used to recognize it. Ignore constant rows. -/
def occurs (t : V → Bool) : Set Ω :=
  {ω | (∃ x, t x = true) ∧ (∃ y, t y = false) ∧ ∀ x, t x = true → A.row ω x = t}

lemma occurs_eq {x : V} {t : V → Bool} (hx : t x = true) (ht : ∃ y, t y = false) :
    A.occurs t = {ω | A.row ω x = t} := by
  ext ω
  refine ⟨fun h => h.2.2 x hx, fun h => ⟨⟨_, hx⟩, ht, ?_⟩⟩
  change A.row ω x = t at h
  intro y hy
  rw [← h] at hy
  exact (A.row_eq (A.row_true.mp hy)).symm.trans h

variable [Fintype V]

/-- Reindex all Boolean vectors using a finite ordinal. Weights of
infinite events are never used in the finite-event identities below. -/
def law : Law V where
  Ω := Fin (Fintype.card (V → Bool))
  finite := inferInstance
  bit := (Fintype.equivFin (V → Bool)).symm
  w i := A.μ.real (A.occurs ((Fintype.equivFin (V → Bool)).symm i))
  pos _ := measureReal_nonneg

/-- The labels for which the component of x misses some point of S. -/
def loss (x : V) (S : Set V) : Set Ω :=
  {ω | A.active ω x ∧ ∃ y ∈ S, ¬ A.rel ω x y}

lemma measurable_row (x : V) (t : V → Bool) :
    MeasurableSet {ω | A.row ω x = t} := by
  have eq : {ω | A.row ω x = t} = ⋂ y, {ω | A.row ω x y = t y} := by
    ext ω
    simp [funext_iff]
  rw [eq]
  refine MeasurableSet.iInter fun y => ?_
  cases t y
  · simp only [row_false]
    exact (A.meas x y).compl
  · simp only [row_true]
    exact A.meas x y

/-- The finite law evaluates a union of drops exactly. Neither a sum
over witnesses nor a factor counting active components appears. -/
theorem law_loss (x : V) (S : Set V) (hf : A.μ (A.loss x S) ≠ ⊤) :
    (∑ i, if A.law.bit i x = true ∧ ∃ y ∈ S, A.law.bit i y = false
      then A.law.w i else 0) = A.μ.real (A.loss x S) := by
  let good (t : V → Bool) := t x = true ∧ ∃ y ∈ S, t y = false
  let T := univ.filter good
  have rowAt (t : V → Bool) (ht : t ∈ T) : A.occurs t = {ω | A.row ω x = t} := by
    obtain ⟨hx, y, _, hy⟩ := (mem_filter.mp ht).2
    exact A.occurs_eq hx ⟨y, hy⟩
  have cover : A.loss x S = ⋃ t ∈ T, A.occurs t := by
    ext ω
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨hx, y, hy, hxy⟩
      have ht : A.row ω x ∈ T := mem_filter.mpr
        ⟨mem_univ _, A.row_true.mpr hx, y, hy, A.row_false.mpr hxy⟩
      exact ⟨_, ht, by rw [rowAt _ ht]; exact rfl⟩
    · rintro ⟨t, ht, h⟩
      rw [rowAt _ ht] at h
      change A.row ω x = t at h
      subst t
      obtain ⟨hx, y, hy, hxy⟩ := (mem_filter.mp ht).2
      exact ⟨A.row_true.mp hx, y, hy, A.row_false.mp hxy⟩
  have disj : Set.PairwiseDisjoint (↑T) A.occurs := by
    intro s hs t ht ne
    change Disjoint (A.occurs s) (A.occurs t)
    rw [rowAt s hs, rowAt t ht]
    exact Set.disjoint_left.mpr fun _ h k => ne (Eq.trans (Eq.symm h) k)
  rw [cover, measureReal_biUnion_finset disj
    (fun t ht => by rw [rowAt t ht]; exact A.measurable_row x t)
    (fun t ht => measure_ne_top_of_subset
      (by rw [cover]; exact Set.subset_biUnion_of_mem ht) hf)]
  change _ = ∑ t ∈ univ.filter good, _
  rw [sum_filter]
  exact Fintype.sum_equiv (Fintype.equivFin (V → Bool)).symm _ _ (fun _ => rfl)

#print axioms row_true
#print axioms row_false
#print axioms row_eq
#print axioms occurs_eq
#print axioms measurable_row
#print axioms law_loss

end System
end GNRS.Column
