import Proofs.Combinatorics.GNRSColumnSeparationCells
import Proofs.Combinatorics.GNRSColumnSeparationTravel
import Proofs.Combinatorics.GNRSColumnThinBand

/-!
# Frontier clipping on actual broad-band cells

The old field is used in its distance orientation and original length
units. Only the bound on its oscillation in a cell is needed to define
the interpolated proposal. The cellular estimate supplies this from
control along paths. The deterministic alternative is independent of
the whole interpolation table and of the fresh height noise. In the
second case we obtain a shortest band path, with a prefix estimate.

See `main-packing.tex`, lines 23–224 of the pinned planar proof.
-/

noncomputable section
namespace GNRS.Column.Root.Contour.Region
open SimpleGraph Interpolation Links

variable {V : Type*} {G : SimpleGraph V} {l : V → V → ℝ} {o : V}
  {R : Root G l o} {D : R.Contour} {I : Set ℝ} {S : Region D I}
  {i : R.Index} {r q : ℝ} {C : Set R.Index} {x y c : S.Point} {s : S.Point → ℝ}

/-- The old field varied by at most one hundredth of the current scale
from a representative chosen before new noises are sampled. -/
def CellVariation (r : ℝ) (C : Set R.Index) (s : S.Point → ℝ) (c : S.Point) : Prop :=
  ∀ w : S.Point, w.col ∈ C → |s w - s c| ≤ r/100

/-- The cell diameter controls the old field by any pathwise bound
valid between columns of the cell, even when the path leaves the cell. -/
lemma cell.variation (w : S.Wide) (thin : 1000*S.a ≤ r/1000) (hi : S.Here i)
    (hc : c.col ∈ S.cell q (r/1000) i)
    (lip : ∀ x : S.Point, x.col ∈ S.cell q (r/1000) i → ∀ d,
      D.links.Travel I x.col x.ht c.col c.ht d → |s x - s c| ≤ d) :
    CellVariation r (S.cell q (r/1000) i) s c := by
  intro x hx
  have near := cell.diameter thin hi hx hc
  rw [w.exact_dist x c (cell.here hi hx) (cell.here hi hc)] at near
  obtain ⟨d,_,p⟩ := w x c (cell.here hi hx) (cell.here hi hc)
  have ll := le_csInf (s := {d | D.links.Travel I x.col x.ht c.col c.ht d})
    ⟨d,p⟩ (fun t h => lip x hx t h)
  linarith only [near,ll]

/-- Frontier values give strict-slope cones. Insert the cap so an
empty frontier is allowed. -/
def offers (r : ℝ) (C : Set R.Index) (s : S.Point → ℝ) (c x : S.Point) : Set ℝ :=
  insert (s c + r) ((fun z => s z + (1-1/10^26)*dist x z) '' S.frontier C)

/-- The target supplied to thin-band interpolation. -/
def envelope (r : ℝ) (C : Set R.Index) (s : S.Point → ℝ) (c x : S.Point) : ℝ :=
  sInf (offers r C s c x)

namespace CellVariation
variable (h : CellVariation r C s c)
include h

lemma bounded (hr : 0 < r) (x : S.Point) : BddBelow (offers r C s c x) := by
  refine ⟨s c - r/100, ?_⟩
  rintro a (e | ⟨z,hz,rfl⟩)
  · change a = _ at e
    linarith only [hr,e]
  · linarith only [(abs_le.mp (h z hz.1)).1, dist_nonneg (x := x) (y := z)]

lemma cap (hr : 0 < r) (x : S.Point) : envelope r C s c x ≤ s c + r :=
  csInf_le (h.bounded hr x) (Set.mem_insert _ _)

/-- The cone based at a frontier point controls the envelope there. -/
lemma boundary (hr : 0 < r) (hx : x ∈ S.frontier C) : envelope r C s c x ≤ s x := by
  have b : envelope r C s c x ≤ s x + (1-1/10^26)*dist x x :=
    csInf_le (h.bounded hr x) (Set.mem_insert_of_mem _ ⟨x,hx,rfl⟩)
  simpa using b

/-- Each competitor at y, including the cap, bounds the lower
envelope at x after the same transportation allowance is added. -/
lemma step (hr : 0 < r) (x y : S.Point) :
    envelope r C s c x - (1-1/10^26)*dist x y ≤ envelope r C s c y := by
  refine le_csInf (Set.insert_nonempty _ _) ?_
  rintro a (e | ⟨z,hz,rfl⟩)
  · change a = s c + r at e
    linarith only [e,h.cap hr x,dist_nonneg (x := x) (y := y)]
  · have b : envelope r C s c x ≤ s z + (1-1/10^26)*dist x z :=
      csInf_le (h.bounded hr x) (Set.mem_insert_of_mem _ ⟨z,hz,rfl⟩)
    linarith only [b,dist_triangle x y z]

theorem contraction (hr : 0 < r) (x y : S.Point) :
    |envelope r C s c x - envelope r C s c y| ≤ (1-1/10^26)*dist x y := by
  apply abs_sub_le_iff.mpr
  have k := h.step hr y x
  rw [dist_comm y] at k
  exact ⟨sub_le_comm.mp (h.step hr x y),sub_le_comm.mp k⟩

/-- Construct the actual finite interpolation table for this cell,
with error and stability on the whole component. -/
theorem interpolate [Fintype V] (w : S.Wide) (hr : 0 < r)
    (width : 1000000*S.a ≤ 1/10^26*(r/10^27/8)) :
    ∃ A : Data S.Point, Interpolated (envelope r C s c) (r/10^27) (1/10^26) A := by
  apply w.interpolate _ (by positivity) (by norm_num) (by norm_num) width
  intro x y _ d p
  exact (h.contraction hr x y).trans (mul_le_mul_of_nonneg_left (p.bounds _) (by norm_num))

end CellVariation

/-- A short descending path with almost maximal drop. All distances
in this predicate are measured in the original band, at scale r. -/
def Descends (r : ℝ) (s : S.Point → ℝ) (x : S.Point) : Prop :=
  ∃ z : S.Point, r/100000 ≤ dist x z ∧ dist x z ≤ r/50 ∧
    s z ≤ s x - dist x z + r/10^24 ∧ D.links.Travel I x.col x.ht z.col z.ht (dist x z)

/-- A descending path rules out a constant old chart. -/
lemma Descends.nonconstant (p : Descends r s x) (hr : 0 < r) :
    ¬ ∀ y, s y = s x := by
  obtain ⟨z,lo,_,fall,_⟩ := p
  intro constant
  linarith only [hr,lo,fall,constant z]

/-- All visits on the chosen path inherit a drop proportional to the
length of the prefix. The old Lipschitz bound pays for the suffix. -/
lemma Descends.prefix (p : Descends r s x)
    (lip : ∀ u v : S.Point, s u - s v ≤ dist u v) :
    ∃ z : S.Point, r/100000 ≤ dist x z ∧ dist x z ≤ r/50 ∧
      D.links.Travel I x.col x.ht z.col z.ht (dist x z) ∧
      ∀ v : S.Point, dist x v + dist v z ≤ dist x z →
        s v ≤ s x - dist x v + r/10^24 := by
  obtain ⟨z,lo,hi,fall,path⟩ := p
  exact ⟨z,lo,hi,path,fun v hv => by linarith only [hv,fall,lip v z]⟩

/-- Kept main update, with interpolation value f and raw shield H. -/
def kept (r old f H : ℝ) := max old (min (f - 4*r/10^27) H)

/-- If the envelope is small, take a near-optimal competitor. The cap
is too high, so this must be a frontier cone, and padding bounds the
distance below. Choose a shortest path to its foot. -/
theorem descend_of_small [Fintype V] (wide : S.Wide) (closed : IsClosed I)
    (hr : 0 < r) (thin : 1000*S.a ≤ r/1000) (here : S.Here x.col)
    (pad : S.padded q (r/1000) (r/1000/50) x.col)
    (h : CellVariation r (S.cell q (r/1000) x.col) s c)
    (small : envelope r (S.cell q (r/1000) x.col) s c x ≤ s x + 7*r/10^27) :
    Descends r s x := by
  have hx := pad.member (by positivity)
  have fall : envelope r (S.cell q (r/1000) x.col) s c x < s x + 8*r/10^27 :=
    by linarith only [hr,small]
  obtain ⟨_,price,cheap⟩ := exists_lt_of_csInf_lt (Set.insert_nonempty _ _) fall
  rcases price with e | ⟨z,hz,rfl⟩
  · change _ = s c + r at e
    linarith only [cheap,e,(abs_le.mp (h x hx)).2,hr]
  have upper := cell.diameter thin here hx hz.1
  have lower := (pad.margin thin).frontier_dist (x := x) hz
  refine ⟨z,by linarith only [lower],by linarith only [upper,hr],?_,
    wide.shortest closed x z here (cell.here here hz.1)⟩
  linarith only [upper,cheap,hr]

variable [Fintype V] {A : Data S.Point} {n : ℕ}

/-- Deduced *before* a table or a height offset is sampled. If a ray
does not exist, every kept update raises the field by more than twice
the error, uniformly in all the fresh interpolation parameters. -/
theorem main_alternative (wide : S.Wide) (closed : IsClosed I)
    (hr : 0 < r) (thin : 1000*S.a ≤ r/1000) (here : S.Here x.col)
    (pad : S.padded q (r/1000) (r/1000/50) x.col)
    (h : CellVariation r (S.cell q (r/1000) x.col) s c)
    (interp : Interpolated (envelope r (S.cell q (r/1000) x.col) s c)
      (r/10^27) (1/10^26) A) :
    Descends r s x ∨ ∀ {n : ℕ} (hn : 0 < n) (a : Table A n) (H : ℝ), s c + 2*r ≤ H →
      s x + 2*r/10^27 < kept r (s x) (Q A hn a x) H := by
  by_cases ray : Descends r s x
  · exact .inl ray
  right
  intro n hn a H plateau
  by_contra! small
  have low := (max_le_iff.mp small).2
  have hf := (min_le_iff.mp low).resolve_right (by
    have hx := pad.member (by positivity)
    linarith only [plateau,hr,(abs_le.mp (h x hx)).2])
  apply ray
  apply descend_of_small wide closed hr thin here pad h
  linarith only [hf,(abs_le.mp (interp.error hn a x here)).1,hr]

/-- The interpolated proposal is strictly inactive on the entire
frontier. This lowers every crossing proposal by at least three errors. -/
theorem main_frontier (hr : 0 < r) (here : S.Here x.col)
    (hx : x ∈ S.frontier C) (h : CellVariation r C s c)
    (interp : Interpolated (envelope r C s c) (r/10^27) (1/10^26) A)
    (hn : 0 < n) (a : Table A n) :
    Q A hn a x - 4*r/10^27 ≤ s x - 3*r/10^27 := by
  linarith only [hr,h.boundary hr hx,(abs_le.mp (interp.error hn a x here)).2]

/-- The same upper bound holds for every table assignment independently
of the size of the interpolation hierarchy. -/
theorem main_movement (hr : 0 < r) (here : S.Here x.col)
    (hx : x.col ∈ C) (h : CellVariation r C s c)
    (interp : Interpolated (envelope r C s c) (r/10^27) (1/10^26) A)
    (hn : 0 < n) (a : Table A n) (H : ℝ) :
    0 ≤ kept r (s x) (Q A hn a x) H - s x ∧
    kept r (s x) (Q A hn a x) H - s x ≤ r + r/100 := by
  refine ⟨sub_nonneg.mpr (le_max_left ..),sub_le_iff_le_add.mpr (max_le ?_ ?_)⟩
  · linarith only [hr]
  apply (min_le_left ..).trans
  linarith only [hr,h.cap hr x,(abs_le.mp (interp.error hn a x here)).2,
    (abs_le.mp (h x hx)).1]

#print axioms cell.variation
#print axioms CellVariation.bounded
#print axioms CellVariation.cap
#print axioms CellVariation.boundary
#print axioms CellVariation.step
#print axioms CellVariation.contraction
#print axioms CellVariation.interpolate
#print axioms Descends.nonconstant
#print axioms Descends.prefix
#print axioms descend_of_small
#print axioms main_alternative
#print axioms main_frontier
#print axioms main_movement

end GNRS.Column.Root.Contour.Region
