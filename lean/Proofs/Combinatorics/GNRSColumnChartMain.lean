import Proofs.Combinatorics.GNRSColumnChartShield
import Proofs.Combinatorics.GNRSColumnSeparationMain

/-!
# Persistence for the main clipping operation

The broad band, the kept eligible cells, and the old distance orientations
are fixed. We use the actual frontier interpolation and the shifted ramp
of main-packing.tex. The cells may be empty at the test ball. If several
cells meet the ball then no proposed field can win, by the frontier margin.
The estimate counts at most one relevant cell in all cases.
-/

noncomputable section
open scoped Classical
namespace GNRS.Column.Root.Contour.Region
open SimpleGraph Interpolation Separation Competition

variable {V I X W B : Type*} {G : SimpleGraph V} {l : V → V → ℝ} {o : V}
  {R : Root G l o} {D : R.Contour} {J : Set ℝ} {S : Region D J} {r κ ρ : ℝ} {m : ℕ}

/-- Spatial formula and height offset in the same table. The caller can
use arbitrary labels for the actual new charts, fixed across the region
once the table is sampled. -/
structure Slots (A : Data S.Point) (I W : Type*) (m : ℕ) where
  cone : Key A ↪ I
  height : I
  fresh : height ∉ Set.range cone
  atomName : Noises I m → Interpolation.Name × Set R.Index → W
  rampName : Noises I m → W

namespace Slots
variable {A : Data S.Point} (slots : Slots A I W m)

/-- Slots read by either of the two branches. -/
def support : Set I := Set.range slots.cone ∪ {slots.height}

lemma disjoint : Disjoint (Set.range slots.cone) {slots.height} :=
  Set.disjoint_singleton_right.mpr slots.fresh

/-- A height branch with fresh noise between 0 and E. -/
def heightField (r κ low c E : ℝ) : Competition.Field I S.Point W m :=
  shifted (fun y => ramp r κ low c y.ht) slots.rampName slots.height (E/m)

lemma heightList {x : X} {view : X → S.Point} (vis : Views S view x ρ)
    (hr : 0 < r) (hk : 0 < κ) (hm : 0 < m) {E : ℝ}
    (large : r/10^56 ≤ E) (small : E ≤ r) (low c : ℝ) :
    Listed x (r/10^56) (r/m) (ρ/κ) {slots.height}
      (fun a y => slots.heightField r κ low c E a (view y)) 1 :=
  ramp_list hr hk hm large small low c (fun y => (view y).ht) x
    slots.rampName slots.height vis.height

end Slots

variable [Fintype V]

/-- Deterministic data of one eligible kept cell. The old function s
is read only where the old chart was available. -/
structure MainClip (S : Region D J) (r : ℝ) where
  C : Set R.Index
  c : S.Point
  s : S.Point → ℝ
  variation : CellVariation r C s c
  A : Data S.Point
  interp : Interpolated (envelope r C s c) (r/10^27) (1/10^26) A

namespace MainClip

/-- The data are available as soon as the old field variation bound is
known. All choices of interpolation precede the current table draw. -/
def create (wide : S.Wide) (hr : 0 < r) (width : 10^6*S.a ≤ 1/10^26*(r/10^27/8))
    {C : Set R.Index} {c : S.Point} {s : S.Point → ℝ} (v : CellVariation r C s c) :
    MainClip S r where
  C := C
  c := c
  s := s
  variation := v
  A := (v.interpolate wide hr (by norm_num at width ⊢; exact width)).choose
  interp := (v.interpolate wide hr (by norm_num at width ⊢; exact width)).choose_spec

variable (M : MainClip S r) (hm : 0 < m) (slots : Slots M.A I W m)

/-- In original units the interpolation is shifted down by 4r/10²⁷.
The raw shield uses the same center value as the interpolation cap. -/
def offer (κ low : ℝ) : Competition.Field I S.Point W m :=
  fun a y => lower
    (signedInput M.A hm slots.cone id (-(4*r/10^27)) true slots.atomName a y)
    (slots.heightField r κ low (M.s M.c) (r/10^27) a y)

/-- Recover the original numerical formula, independently of tie rules. -/
lemma formula (κ low : ℝ) (a : Noises I m) (y : S.Point) :
    (M.offer hm slots κ low a y).1 = min (Q M.A hm (a ∘ slots.cone) y - 4*r/10^27)
      (ramp r κ low (M.s M.c) y.ht + r/10^27/m * (a slots.height).val) := by
  simp only [offer, lower_val, signedInput, withSign, ↓reduceIte, id_eq, Slots.heightField, shifted]
  rw [neg_add_eq_sub]

variable {x : X} {view : X → S.Point}

/-- In a full cell the only candidates are the common ancestor list
and the height shield. -/
theorem listed (vis : Views S view x ρ) (hr : 0 < r)
    (width : 10^6*S.a ≤ 1/10^26*(r/10^27/8)) (hk : 0 < κ) (tiny : κ ≤ 1/10^6)
    (rad : ρ ≤ r/10^58) (low : ℝ) :
    Listed x (r/10^56) (r/m) (ρ/κ) slots.support
      (fun a y => M.offer hm slots κ low a (view y)) (6*(generations (1/10^26)+1)+1) := by
  have cones := vis.cones M.interp width hr hk tiny (by linarith only [hr])
    (by linarith only [hr]) rad hm slots.cone (-(4*r/10^27)) true slots.atomName
  have height := slots.heightList vis hr hk hm (E := r/10^27) (by linarith only [hr])
    (by linarith only [hr]) low (M.s M.c)
  exact cones.lower height slots.disjoint

/-- A crossed cell is unchanged even if the crossing is at a zero-cost
switch and the cell's radial origin is exactly a boundary. Only the
old oscillation along paths through the ball's center is used. -/
theorem crossing (vis : Views S view x ρ) (hr : 0 < r) (rad : ρ ≤ r/10^58)
    (κ low : ℝ) (y z : X) (inside : (view y).col ∈ M.C) (outside : (view z).col ∉ M.C)
    (old : ∀ w ∈ ball (view x) ρ, w.col ∈ M.C → M.s w - M.s (view y) ≤ 2*ρ)
    (a : Noises I m) :
    (M.offer hm slots κ low a (view y)).1 ≤ M.s (view y) := by
  obtain ⟨p,edge,path,close⟩ := ball_frontier (vis.paths y) (vis.paths z) inside outside
  have here := reachable vis.here path
  have margin := main_frontier hr here edge M.variation M.interp hm (a ∘ slots.cone)
  have variation := (abs_le.mp (M.interp.slope hm (a ∘ slots.cone) (view y) p
    (vis.reaches y) here)).2
  rw [M.formula]
  exact (min_le_left ..).trans (by linarith only [margin, variation, close, old p path edge.1, hr, rad])

/-- The endpoint margin is deterministic even at the upper endpoint of
the offset grid. It is needed for gluing before taking any probabilities. -/
lemma ends (hr : 0 < r) (κ low : ℝ) (a : Noises I m) (y : S.Point) (inside : y.col ∈ M.C)
    (edge : y.ht ≤ low ∨ low + κ*10^6*r ≤ y.ht) :
    (M.offer hm slots κ low a y).1 ≤ M.s y - r/2 := by
  rw [M.formula,ramp_ends _ edge]
  apply (min_le_right ..).trans
  linarith only [hr,(abs_le.mp (M.variation y inside)).1,
    (grid_range hm (by positivity : 0 ≤ r/10^27) (a slots.height)).2]

section Many
variable [Fintype B] [Fintype I] [DecidableEq I]

/-- Conditional persistence on all broad-band representatives at once.
The index set can consist of precisely the eligible kept cells. Their
numerical old fields only have to agree with the common old chart where
they act. No radial boundary event is removed from this estimate. -/
theorem persistence (vis : Views S view x ρ) (hr : 0 < r)
    (width : 10^6*S.a ≤ 1/10^26*(r/10^27/8)) (hk : 0 < κ) (tiny : κ ≤ 1/10^6)
    (rad : ρ ≤ r/10^58) (low : ℝ) (cells : B → MainClip S r)
    (draw : ∀ b, Slots (cells b).A I W m)
    (disj : ∀ b c, b ≠ c → Disjoint (cells b).C (cells c).C)
    (old : X → ℝ) (tag : W) (oldVar : ∀ y, |old y - old x| ≤ ρ)
    (agree : ∀ b y, (view y).col ∈ (cells b).C → (cells b).s (view y) = old y)
    (lip : ∀ b y, (view y).col ∈ (cells b).C → ∀ w ∈ ball (view x) ρ, w.col ∈ (cells b).C →
      (cells b).s w - (cells b).s (view y) ≤ 2*ρ)
    (out : Competition.Field I X W m)
    (h : ∀ a y, Maximum (old y,tag) (fun b => (view y).col ∈ (cells b).C)
      (fun b => (cells b).offer hm (draw b) κ low a (view y)) (out a y)) :
    mass uniform (fun a => ∃ y, (out a x).2 ≠ (out a y).2) ≤
      ((1 : ℝ) * (6*(generations (1/10^26)+1)+1 : ℕ) + 1)^2 *
        (4*(ρ/κ) + r/m) / (r/10^56) := by
  let dom := fun b y => (view y).col ∈ (cells b).C
  let input := fun b a y => (cells b).offer hm (draw b) κ low a (view y)
  have sub : Subsingleton (Full dom) := by
    refine ⟨fun b c => Subtype.ext (by_contra fun ne => ?_)⟩
    exact Set.disjoint_left.mp (disj _ _ ne) (b.2 x) (c.2 x)
  have pos : 0 ≤ ρ := dist_nonneg.trans (vis.within x)
  have room : ρ ≤ ρ/κ := by linarith only [slope_room hk tiny pos,pos]
  have off : Inactive dom input old := by
    rintro b y hy ⟨z,hz⟩ a
    rw [← agree b y hy]
    exact (cells b).crossing hm (draw b) vis hr rad κ low y z hy hz (lip b y hy) a
  have size : Fintype.card (Full dom) ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr sub
  simpa only [Nat.cast_one] using
    persist (support := fun b => (draw b).support) (dom := dom) (input := input)
      (out := out) h off (fun y => (oldVar y).trans room)
      (fun b c ne => (ne (sub.elim b c)).elim)
      (fun b => (cells b.1).listed hm (draw b.1) vis hr width hk tiny rad low)
      size (by positivity) (by positivity) (by positivity)
end Many

#print axioms Slots.disjoint
#print axioms Slots.heightList
#print axioms create
#print axioms formula
#print axioms listed
#print axioms crossing
#print axioms ends
#print axioms persistence
end MainClip
end GNRS.Column.Root.Contour.Region
