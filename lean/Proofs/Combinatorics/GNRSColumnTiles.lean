import Proofs.Combinatorics.GNRSColumnCatalog

/-!
# Finitely many height bands and their component indices

Only height bands containing an original vertex can have an available
main cell or a surviving secondary group. We process all components of
these finitely many bands. A point on a shared endpoint of consecutive
closed bands belongs to the upper tile for indexing. Both actual clipping
formulas there are inactive.

A ball far from the grid boundaries uses the same component index
throughout, even at zero-distance switches. This is the indexing fact
needed to use one component marginal in the persistence estimate.
-/

noncomputable section
open scoped Classical
namespace GNRS.Column.Root.Contour
open SimpleGraph Separation Links.Schedule

variable {V : Type*} {G : SimpleGraph V} {l : V → V → ℝ} {o : V} {R : Root G l o}
  {D : R.Contour} {M w t : ℝ} {n : ℕ}

/-- A shifted tiling together with the fixed common floor on band caps. -/
structure Tiles (D : R.Contour) (M w : ℝ) (n : ℕ) where
  width : 0 < w
  shift : Fin (n+1)

namespace Tiles
variable [Fintype V] (T : Tiles D M w n)

def idx (h : ℝ) := Tiling.index w T.shift h
def low (k : ℤ) := Tiling.edge w T.shift k
def band (k : ℤ) := Set.Icc (T.low k) (T.low k + w)

def catalog (k : ℤ) : Catalog D (T.band k) w M :=
  Catalog.atHeight D M (T.low k) T.width

/-- The active height bands, counted once even if many vertices
occupy a common band. -/
abbrev Levels := Set.range (fun x : V => T.idx (point R x).2)

instance levels_finite : Fintype T.Levels := (Set.finite_range _).fintype

/-- One distinguished index per connected component. -/
abbrev Centers (k : ℤ) := Set.range (fun i => ((T.catalog k).get i).u)

instance centers_finite (k : ℤ) : Fintype (T.Centers k) := (Set.finite_range _).fintype

abbrev Site := Σ k : T.Levels, T.Centers k.val

def slot (k : T.Levels) (i : R.Index) : T.Site :=
  ⟨k,⟨((T.catalog k).get i).u,Set.mem_range_self i⟩⟩

def piece (z : T.Site) : D.Region (T.band z.1) := (T.catalog z.1).get z.2.val

/-- A catalog is idempotent at its chosen origin. -/
lemma at_origin (k : ℤ) (i : R.Index) :
    (T.catalog k).get ((T.catalog k).get i).u = (T.catalog k).get i :=
  (T.catalog k).canonical _ _ ⟨0,.start ((T.catalog k).get i).band.mid⟩

lemma piece_slot (k : T.Levels) (i : R.Index) :
    T.piece (T.slot k i) = (T.catalog k).get i := T.at_origin k i

lemma piece_center (z : T.Site) : (T.piece z).u = z.2.val := by
  obtain ⟨i,hi⟩ := z.2.property
  change ((T.catalog z.1).get i).u = _ at hi
  change ((T.catalog z.1).get z.2.val).u = z.2.val
  rw [← hi,T.at_origin]

lemma here (k : T.Levels) (i : R.Index) : (T.piece (T.slot k i)).Here i := by
  rw [piece_slot]
  exact (T.catalog k).here i

lemma wide (z : T.Site) : (T.piece z).Wide := (T.catalog z.1).wide _
lemma tall (z : T.Site) : M < (T.piece z).B := (T.catalog z.1).tall _
lemma size (z : T.Site) : (T.piece z).a = w := (T.catalog z.1).width _

/-- Vertical index at a marked vertex. -/
def level (x : V) : T.Levels := ⟨T.idx (point R x).2, Set.mem_range_self x⟩

def lookup (k : ℤ) (i : R.Index) : Option T.Site :=
  if h : k ∈ T.Levels then some (T.slot ⟨k,h⟩ i) else none

def loc (x : R.Index × ℝ) := T.lookup (T.idx x.2) x.1

lemma lookup_level (k : T.Levels) (i : R.Index) :
    T.lookup k.val i = some (T.slot k i) := by
  rw [lookup,dite_eq_left k.property]

lemma lookup_same {i j : R.Index} {k : ℤ}
    (eq : (T.catalog k).get i = (T.catalog k).get j) : T.lookup k i = T.lookup k j := by
  unfold lookup
  by_cases h : k ∈ T.Levels
  · rw [dite_eq_left h,dite_eq_left h]
    exact congrArg some (congrArg (Sigma.mk (β := fun v : T.Levels => T.Centers v.val) ⟨k,h⟩)
      (Subtype.ext (congrArg Region.u eq)))
  · rw [dite_eq_right h,dite_eq_right h]

/-- Every point strictly inside the band of an active component has
the requested label. This covers every nontrivial award. -/
theorem loc_of_interior (z : T.Site) {x : R.Index × ℝ}
    (inside : x.2 ∈ Set.Ioo (T.low z.1) (T.low z.1 + w))
    (visit : (T.piece z).Here x.1) : T.loc x = some z := by
  have idx : T.idx x.2 = z.1.val :=
    (Tiling.index_iff T.width T.shift _ _).mpr ⟨inside.1.le,inside.2⟩
  have eq : (T.catalog z.1).get x.1 = T.piece z :=
    (T.catalog z.1).canonical _ _ visit
  rw [loc,idx,lookup_level]
  exact congrArg some (congrArg (Sigma.mk z.1)
    (Subtype.ext ((congrArg Region.u eq).trans (T.piece_center z))))

lemma loc_vertex {x : V} {k : T.Levels} (eq : T.idx (point R x).2 = k.val) :
    T.loc (point R x) = some (T.slot k (.inl x)) := by
  rw [loc,eq,lookup_level]
  rfl

/-- The route to any representative of the metric ball lies in the
same closed band. Its two columns must use the same catalog entry. -/
theorem loc_ball {x : V}
    (avoid : ¬ Boundary (Tiling.step w n) (point R x).2 t T.shift)
    (y : R.Index × ℝ) (near : D.links.metric (point R x) y ≤ t) :
    T.loc y = T.loc (point R x) := by
  have within : ∀ h, |h - (point R x).2| ≤ t → h ∈ T.band (T.idx (point R x).2) :=
    Tiling.covers T.width avoid
  have sort : T.idx y.2 = T.idx (point R x).2 :=
    (Tiling.inside T.width avoid ((D.links.height_le _ _).trans near)).2.2
  have path := (D.links.shortest (point R x) y).in_band fun h hh => within h (hh.trans near)
  rw [loc,loc,sort]
  exact T.lookup_same ((T.catalog _).along path)

#print axioms catalog
#print axioms levels_finite
#print axioms centers_finite
#print axioms at_origin
#print axioms piece_slot
#print axioms piece_center
#print axioms here
#print axioms wide
#print axioms tall
#print axioms size
#print axioms lookup_level
#print axioms lookup_same
#print axioms loc_of_interior
#print axioms loc_vertex
#print axioms loc_ball

end Tiles
end GNRS.Column.Root.Contour
