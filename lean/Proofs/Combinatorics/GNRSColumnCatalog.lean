import Proofs.Combinatorics.GNRSColumnChartTiling
import Proofs.Combinatorics.GNRSColumnSeparationTransfer

/-!
# Simultaneous origins and caps in each height band

All points of a component must read one radial origin, cap, and
interpolation problem. We choose them from the set of columns reachable
at midheight. This set is unchanged on a component. Only origins are
chosen here, independently of the later shifts of radial layers.
-/

noncomputable section
open scoped Classical
namespace GNRS.Column.Root.Contour
open SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {l : V → V → ℝ} {o : V}
  {R : Root G l o} {D : R.Contour} {I : Set ℝ} {m a M r : ℝ} {u v : R.Index}

/-- One choice of a wide region for each component at a fixed band.
The lower bound M will accommodate old caps and the current scale. -/
structure Catalog (D : R.Contour) (I : Set ℝ) (a M : ℝ) where
  get : R.Index → D.Region I
  here : ∀ i, (get i).Here i
  canonical : ∀ i j, (get i).Here j → get j = get i
  wide : ∀ i, (get i).Wide
  tall : ∀ i, M < (get i).B
  width : ∀ i, (get i).a = a

namespace Catalog

/-- Midheight reachability in the fixed band is symmetric and transitive
by reversing and concatenating band travels. -/
def component (D : R.Contour) (I : Set ℝ) (m : ℝ) (i : R.Index) : Set R.Index :=
  {j | ∃ r, D.links.Travel I i m j m r}

lemma component_eq (mem : v ∈ component D I m u) :
    component D I m v = component D I m u := by
  obtain ⟨_,p⟩ := mem
  ext w
  exact ⟨fun ⟨_,q⟩ => ⟨_,p.join q⟩, fun ⟨_,q⟩ => ⟨_,p.back.join q⟩⟩

/-- There is one simultaneous choice, independent of the order in
which points of a connected component are queried. -/
theorem exists_catalog [Fintype V] (D : R.Contour) (M : ℝ) (ha : 0 < a)
    (mid : m ∈ I) (width : ∀ t ∈ I, |m-t| ≤ a/2) :
    Nonempty (Catalog D I a M) := by
  let origin (A : Set R.Index) := if h : A.Nonempty then h.choose else Sum.inl o
  let pick (i : R.Index) := origin (component D I m i)
  have picked (i) : pick i ∈ component D I m i := by
    have hn : (component D I m i).Nonempty := ⟨i,0,.start mid⟩
    unfold pick origin
    rw [dite_eq_left hn]
    exact hn.choose_spec
  choose S base middle size wide tall using fun i => Region.wide_above D a m M i ha mid width
  have relates (i j) : (S (pick i)).Here j ↔ j ∈ component D I m i := by
    unfold Region.Here
    rw [base,middle]
    exact Set.ext_iff.mp (component_eq (picked i)) j
  refine ⟨⟨fun i => S (pick i), ?_, ?_, fun i => wide _, fun i => tall _, fun i => size _⟩⟩
  · exact fun i => (relates i i).mpr ⟨0,.start mid⟩
  · intro i j hj
    exact congrArg S (congrArg origin (component_eq ((relates i j).mp hj)))

/-- The canonical component catalog for an interval of given width. -/
def atHeight [Fintype V] (D : R.Contour) (M low : ℝ) (ha : 0 < a) :
    Catalog D (Set.Icc low (low+a)) a M :=
  Classical.choice (exists_catalog D M ha
    (show low + a/2 ∈ Set.Icc low (low+a) from ⟨by linarith,by linarith⟩)
    (fun t h => abs_le.mpr ⟨by linarith only [h.2],by linarith only [h.1]⟩))

variable (C : Catalog D I a M)

/-- All visits of a path use the catalog entry of its initial column. -/
lemma along {h k t : ℝ} (path : D.links.Travel I u h v k t) : C.get v = C.get u := by
  apply C.canonical
  obtain ⟨_,first⟩ := C.here u
  exact ⟨_, ((first.vertical path.back.finish).join path).vertical (C.get u).band.mid⟩

end Catalog

namespace Catalog
variable (C : Catalog D I a M)

/-- Every column in a smaller component belongs to the broad
component chosen at the same seed. -/
theorem subordinate {J : Set ℝ} {b L : ℝ} (E : Catalog D J b L)
    (sub : J ⊆ I) (hv : (E.get u).Here v) : (C.get u).Here v := by
  obtain ⟨_,first⟩ := E.here u
  obtain ⟨_,last⟩ := hv
  have walk := (first.back.join last).enlarge sub
  rw [← C.along walk]
  exact C.here v

/-- Changing representatives inside a radial cell preserves the
band origin, hence also the radial value function. -/
theorem same_cell {q δ : ℝ} (mem : v ∈ (C.get u).cell q δ u) :
    C.get v = C.get u := C.canonical _ _ (Region.cell.here (C.here u) mem)

end Catalog

namespace Base

/-- Only ordinary cones have a cap for the sublevel test. -/
def ceiling [Fintype V] (f : D.Base I) : ℝ :=
  match f with
  | .cone _ _ B _ _ => B
  | _ => 0
end Base

variable [Fintype V] {F : R.Duo}

/-- At a fixed step all actual vertex formulas have one common
finite upper bound on their caps. The catalog is chosen before
selecting the band and radial offsets. -/
theorem cap_floor (A : D.Valid (1/10^70) r false (F 0)) :
    ∃ M : ℝ, r ≤ M ∧ ∀ x i h B hh hp,
      (oldAt A x).base = Base.cone i h B hh hp → B ≤ M := by
  obtain ⟨b,hb⟩ := (Set.finite_range (fun x => (oldAt A x).base.ceiling)).bddAbove
  refine ⟨max r b,le_max_left ..,?_⟩
  intro x i h B hh hp e
  have le : (oldAt A x).base.ceiling ≤ b := hb (Set.mem_range_self x)
  rw [e] at le
  exact le.trans (le_max_right ..)

#print axioms Catalog.component_eq
#print axioms Catalog.exists_catalog
#print axioms Catalog.atHeight
#print axioms Catalog.along
#print axioms Catalog.subordinate
#print axioms Catalog.same_cell
#print axioms cap_floor
end GNRS.Column.Root.Contour
