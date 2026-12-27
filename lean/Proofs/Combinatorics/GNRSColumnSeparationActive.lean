import Proofs.Combinatorics.GNRSColumnSeparationKeys
import Proofs.Combinatorics.GNRSColumnChartBatch

/-!
# Constructing the main proposals of an actual frame

A kept cell has an old-chart witness. Its small intrinsic diameter
transfers that witness to every representative on the cell. Common
names throughout the required balls and the pathwise slope on the
whole band follow, so interpolation can be fixed before the draw.
-/

noncomputable section
open scoped Classical
namespace GNRS.Column.Root.Contour.Region.Active
open SimpleGraph Problem Separation

variable {V : Type*} {G : SimpleGraph V} {l : V → V → ℝ} {o : V}
  {R : Root G l o} {D : R.Contour} {F : R.Duo} {r : ℝ} {x : V}
  {I : Set ℝ} {S : D.Region I} {n : ℕ} {j : Fin (n+1)}
  {c : Set R.Index → Bool} (b : S.Active F r j c)

/-- Choose the witness vertex from which we read the old chart. -/
def anchor : V := b.2.1.choose

lemma inside : (Links.Schedule.point R b.anchor).2 ∈ I := b.2.1.choose_spec.1

def center : S.Point := vertex S b.anchor b.inside

lemma here : S.Here b.center.col := b.2.1.choose_spec.2.1

lemma together : D.links.Together F b.anchor (5*r) := b.2.1.choose_spec.2.2.1

lemma shape : b.val = S.mainKey r j b.center.col := b.2.1.choose_spec.2.2.2

lemma contains (hr : 0 < r) : b.center.col ∈ b.val := by
  rw [b.shape]
  exact radialKey.self (by positivity)

lemma related {i : R.Index} (h : i ∈ b.val) : S.Here i := by
  rw [b.shape] at h
  exact cell.here b.here h

variable [Fintype V] (hr : 0 < r) (wide : S.Wide) (closed : IsClosed I)
  (width : S.a = r/10^64) (A : D.Valid (1/10^70) r false (F 0))

/-- This is the chart read by this entire proposal. -/
def key := (F 0).name (point b.center)

include hr wide closed width

/-- Every point in the cell is intrinsically close to its center,
and hence close also in the unrestricted metric. -/
theorem close {w : S.Point} (mem : w.col ∈ b.val) :
    D.links.metric (point b.center) (point w) < r/100 := by
  have start := b.contains hr
  rw [b.shape] at mem start
  have h := cell.small (x := b.center) (y := w) wide closed
    (by linarith only [hr,width] : 1000*S.a ≤ r/1000) b.here start mem
  linarith only [h]

theorem named {w : S.Point} (mem : w.col ∈ b.val) :
    (F 0).name (point w) = b.key := by
  apply b.together 0
  have reach := b.close hr wide closed width mem
  change D.links.metric (point b.center) (point w) ≤ _
  linarith only [reach,hr]

theorem common {w : S.Point} (mem : w.col ∈ b.val) :
    (F 0).common D.links.metric (point w) r := by
  intro z hz
  rw [b.named hr wide closed width mem]
  apply b.together 0
  change D.links.metric (point b.center) z ≤ _
  linarith only [b.close hr wide closed width mem,hz,hr,
    D.links.metric_triangle (point b.center) (point w) z]

omit wide closed in
/-- The whole height band lies inside the old chart's interval, by
vertically transporting the center before invoking its name test. -/
theorem sub : I ⊆ (A.model b.key).band := by
  intro t ht
  have same := b.together 0 (b.center.col,t) (by
    change D.links.metric (b.center.col,b.center.ht) (b.center.col,t) ≤ _
    rw [D.links.line_metric]
    have h := S.band.width t ht
    rw [abs_sub_comm] at h
    linarith only [hr,width,h,S.band.width _ b.center.mem,abs_sub_le t S.m b.center.ht])
  have hm := A.mem (b.center.col,t)
  rw [same] at hm
  exact hm

omit hr wide closed width in
lemma plain : (A.model b.key).base.isOrdered = false := by
  exact Bool.eq_false_iff.mpr fun h => Bool.false_ne_true (A.ordered (point b.center) h)

omit closed in
/-- A shortest path is allowed to exit the cell. The old cone
comparison remains defined throughout the entire height band. -/
theorem variation :
    CellVariation r b.val ((A.model b.key).raw ∘ point) b.center := by
  have start := b.contains hr
  rw [b.shape] at start ⊢
  refine cell.variation wide (by linarith only [hr,width]) b.here start ?_
  intro w _ d p
  exact Base.ordinary _ (b.plain A) (x := point b.center) (y := point w)
    (p.back.enlarge (b.sub hr width A))

/-- The broad width is small enough for the main interpolation.
The resulting proposal does not depend on any current noise. -/
def clip : MainClip S r :=
  MainClip.create wide hr (by linarith only [width,hr]) (b.variation hr wide width A)

omit closed in
lemma clip_cell : (b.clip hr wide width A).C = b.val := rfl

omit closed in
lemma clip_raw : (b.clip hr wide width A).s = (A.model b.key).raw ∘ point := rfl

/-- Reading from any other vertex in the same cell gives exactly the
same formula as a function on the whole band. -/
theorem clip_at (hx : (Links.Schedule.point R x).2 ∈ I) (mem : Sum.inl x ∈ b.val) :
    (b.clip hr wide width A).s = (oldAt A x).raw ∘ point := by
  have name := b.named hr wide closed width (w := vertex S x hx) mem
  change (F 0).name (Links.Schedule.point R x) = b.key at name
  rw [clip_raw,oldAt,name]

#print axioms inside
#print axioms here
#print axioms together
#print axioms shape
#print axioms contains
#print axioms related
#print axioms close
#print axioms named
#print axioms common
#print axioms sub
#print axioms plain
#print axioms variation
#print axioms clip
#print axioms clip_cell
#print axioms clip_raw
#print axioms clip_at

end GNRS.Column.Root.Contour.Region.Active

namespace GNRS.Column.Root.Contour.Region
open SimpleGraph Problem Separation

variable {V N : Type*} [Fintype V] {G : SimpleGraph V} {l : V → V → ℝ} {o : V}
  {R : Root G l o} {D : R.Contour} {F : R.Duo} {r low : ℝ} {I : Set ℝ}
  {S : D.Region I} {n m : ℕ}

/-- Assemble the main batch for any fixed activation table. The caller
may allocate slots in a larger noise space used by all proposals. -/
def mainBatch (A : D.Valid (1/10^70) r false (F 0)) (hr : 0 < r)
    (band : I = Set.Icc low (low+r/10^64)) (wide : S.Wide) (width : S.a = r/10^64)
    (j : Fin (n+1)) (c : Set R.Index → Bool) (hm : 0 < m)
    (slots : ∀ b : S.Active F r j c, Slots (b.clip hr wide width A).A N Unit m) :
    MainBatch A S (S.Active F r j c) N m low where
  band := by rw [band,show (1:ℝ)/10^70*10^6*r = r/10^64 by ring]
  hm := hm
  clip b := b.clip hr wide width A
  slots := slots
  key b := b.key
  disjoint := Region.disjoint hr
  eligible b w mem := by
    have closed : IsClosed I := by rw [band]; exact isClosed_Icc
    exact ⟨b.related mem,b.named hr wide closed width (w := w) mem,
      b.common hr wide closed width (w := w) mem,rfl⟩

#print axioms mainBatch

end GNRS.Column.Root.Contour.Region
