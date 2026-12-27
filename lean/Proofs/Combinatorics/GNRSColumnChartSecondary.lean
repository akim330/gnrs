import Proofs.Combinatorics.GNRSColumnChartSphere

/-!
# Secondary proposals and exact domain margins

Use one narrow component of an admitted group as in secondary.tex.
The representative value is fixed across components. For each component
we interpolate 0.9 times the distance to its actual seeds, and use
independent additive offsets for the height shield and ordered support.
The support is active only in ordinary charts. Its unused offset is
allowed in the full table for ordered charts.
-/

noncomputable section
open scoped Classical
namespace GNRS.Column
open Separation

namespace Competition
variable {I X W : Type*} {x : X} {m N M : ℕ} {S T : Set I} {F G : Field I X W m}
  {q η t : ℝ}

/-- A larger reserved block may contain slots unused by this branch. -/
lemma Listed.reserve (h : Listed x q η t S F N) (sub : S ⊆ T) (le : N ≤ M) :
    Listed x q η t T F M := by
  obtain ⟨A, size⟩ := h
  refine ⟨{
    J := A.J
    finite := A.finite
    val := A.val
    name := A.name
    cover := A.cover
    candidate := A.candidate
    variation := A.variation
    own := ?_
    reads := fun j i hi => A.reads j i (fun h => hi (sub h))
    distinct := A.distinct
  }, size.trans le⟩
  intro j
  obtain ⟨i,hi,test⟩ := A.own j
  exact ⟨i,sub hi,test⟩

#print axioms Listed.reserve
end Competition

namespace Root.Contour.Region
open SimpleGraph Interpolation Competition
variable {V I X W : Type*} {G : SimpleGraph V} {l : V → V → ℝ} {o : V}
  {R : Root G l o} {D : R.Contour} {J : Set ℝ} {S : Region D J} {r κ ρ : ℝ} {m : ℕ}

/-- The two extra offsets and all interpolation noises occupy distinct
coordinates in the same product. -/
structure SecondarySlots (A : Data S.Point) (I W : Type*) (m : ℕ) extends Slots A I W m where
  ordered : I
  reserve : ordered ∉ toSlots.support
  orderedName : Noises I m → W

def SecondarySlots.used {A : Data S.Point} (slots : SecondarySlots A I W m) : Set I :=
  slots.support ∪ {slots.ordered}

variable [Fintype V]

/-- Kept proposal for exactly one of the narrow components. All data
here are fixed before the current interpolation table is drawn. -/
structure SecondaryClip (S : Region D J) (r : ℝ) where
  F : Seeds S
  ordinary : Bool
  c : ℝ
  old : S.Point → ℝ
  L : S.Point → ℝ
  A : Data S.Point
  interp : Interpolated (fun y => 9/10 * F.gap y) (r/10^11) (1/10) A

namespace SecondaryClip

/-- Prepare one group without requiring the representative to belong to
the same narrow component as the active seeds. -/
def create (wide : S.Wide) (hr : 0 < r) (width : 10^6*S.a ≤ 1/10*(r/10^11/8))
    (F : Seeds S) (ordinary : Bool) (c : ℝ) (old L : S.Point → ℝ) : SecondaryClip S r where
  F := F
  ordinary := ordinary
  c := c
  old := old
  L := L
  A := (F.interpolate wide hr width).choose
  interp := (F.interpolate wide hr width).choose_spec

variable (M : SecondaryClip S r) (hm : 0 < m) (slots : SecondarySlots M.A I W m)

/-- The proposal is defined only up to radius R = 10⁻⁸r. -/
def domain (y : S.Point) := M.F.gap y ≤ r/10^8

/-- The two distinct boundary tests. No assumption of a separating
margin is made. In the ordinary case L is an ordered minorant. -/
structure Boundary (M : SecondaryClip S r) : Prop where
  support : M.ordinary = true → ∀ y, M.domain y → M.L y ≤ M.old y
  admitted : M.ordinary = false → ∀ w ∈ M.F.points, ∀ u : S.Point, S.Here u.col →
    dist w u = r/10^8 → M.c - 65*r/10^10 ≤ M.old u

/-- Ordered major slope four in original distance units. -/
def orderedBase (y : S.Point) := M.c + 5*r/10^10 + 4 * (M.L y - M.c)

/-- Common height shield and the spatial proposal, with two
independent offsets on the endpoint grids. -/
def offer (κ low : ℝ) : Competition.Field I S.Point W m :=
  fun a y =>
    let shallow := signedInput M.A hm slots.cone id (M.c + 5*r/10^10) false slots.atomName a y
    let ordered := shifted M.orderedBase slots.orderedName slots.ordered (r/10^11/m) a y
    let height := slots.heightField r κ low M.c (r/10^11) a y
    lower height (if M.ordinary then lower shallow ordered else shallow)

/-- Formula in the orientation of the old field. -/
lemma formula (κ low : ℝ) (a : Noises I m) (y : S.Point) :
    (M.offer hm slots κ low a y).1 =
      let shallow := M.c + 5*r/10^10 - Q M.A hm (a ∘ slots.cone) y
      let ordered := M.c + 5*r/10^10 + 4 * (M.L y - M.c) + r/10^11/m * (a slots.ordered).val
      let height := ramp r κ low M.c y.ht + r/10^11/m * (a slots.height).val
      min height (if M.ordinary then min shallow ordered else shallow) := by
  cases e : M.ordinary <;>
    simp only [offer, e, Bool.false_eq_true, ↓reduceIte, lower_val, signedInput, withSign,
      Slots.heightField, shifted, orderedBase, id_eq, sub_eq_add_neg]

/-- A near-boundary point cannot improve the old branch: if the field
is too low in an ordinary chart, use the ordered support instead. -/
lemma inactive_near (hr : 0 < r) (boundary : M.Boundary) (κ low : ℝ)
    (y : S.Point) (here : S.Here y.col) (inside : M.domain y)
    (near : r/10^8 - r/10^11 ≤ M.F.gap y)
    (high : M.ordinary = false → M.c - 7*r/10^9 ≤ M.old y) (a : Noises I m) :
    (M.offer hm slots κ low a y).1 ≤ M.old y - r/10^9 := by
  have err := (abs_le.mp (M.interp.error hm (a ∘ slots.cone) y here)).1
  have shallow (h : M.c - 7*r/10^9 ≤ M.old y) :
      M.c + 5*r/10^10 - Q M.A hm (a ∘ slots.cone) y ≤ M.old y - r/10^9 := by
    linarith only [hr,h,err,near]
  rw [M.formula]
  dsimp only
  apply (min_le_right ..).trans
  split
  · rename_i ordinary
    rcases le_total (M.c - 7*r/10^9) (M.old y) with h | h
    · exact (min_le_left ..).trans (shallow h)
    exact (min_le_right ..).trans (by linarith only [hr,h,boundary.support ordinary y inside,
      (grid_range hm (by positivity : 0 ≤ r/10^11) (a slots.ordered)).2])
  · exact shallow (high (Bool.eq_false_iff.mpr ‹_›))

/-- The exact distance boundary is below the old field before gluing. -/
lemma edge (hr : 0 < r) (boundary : M.Boundary) (κ low : ℝ)
    (y : S.Point) (here : S.Here y.col) (edge : M.F.gap y = r/10^8) (a : Noises I m) :
    (M.offer hm slots κ low a y).1 ≤ M.old y - r/10^9 := by
  refine M.inactive_near hm slots hr boundary κ low y here edge.le
    (by linarith only [edge,hr]) ?_ a
  intro ordered
  have h := boundary.admitted ordered _ (M.F.member y) y here ((dist_comm ..).trans edge)
  linarith only [hr,h]

/-- Endpoint nonaction is uniform over all height offsets. -/
lemma ends (hr : 0 < r) (κ low : ℝ) (a : Noises I m) (y : S.Point)
    (close : M.c - M.old y ≤ r/2)
    (edge : y.ht ≤ low ∨ low + κ*10^6*r ≤ y.ht) :
    (M.offer hm slots κ low a y).1 ≤ M.old y - r/4 := by
  rw [M.formula]
  dsimp only
  apply (min_le_left ..).trans
  rw [ramp_ends _ edge]
  linarith only [hr,close,(grid_range hm (by positivity : 0 ≤ r/10^11) (a slots.height)).2]

variable {x : X} {view : X → S.Point}

/-- A proposal cut off somewhere on the ball is inactive wherever it
is defined on that ball. Admission is invoked at the exact boundary
point constructed from the narrow-band center paths. -/
theorem crossing (vis : Views S view x ρ) (convex : Set.OrdConnected J)
    (hr : 0 < r) (rad : ρ ≤ r/10^58) (boundary : M.Boundary)
    (κ low : ℝ) (y z : X) (inside : M.domain (view y)) (outside : ¬ M.domain (view z))
    (lip : ∀ u ∈ ball (view x) ρ, M.domain u → M.old u - M.old (view y) ≤ 10*ρ)
    (a : Noises I m) :
    (M.offer hm slots κ low a (view y)).1 ≤ M.old (view y) := by
  obtain ⟨u,hu,eq,close⟩ := M.F.boundary convex (vis.paths y) (vis.paths z)
    inside (lt_of_not_ge outside)
  have near : r/10^8 - r/10^11 ≤ M.F.gap (view y) := by
    linarith only [hr,rad,eq,close,(abs_le.mp (M.F.short (view y) u)).1]
  refine (M.inactive_near hm slots hr boundary κ low _ (vis.reaches y) inside near ?_ a).trans
    (sub_le_self _ (by positivity))
  intro ordered
  have h := boundary.admitted ordered _ (M.F.member u) u (reachable vis.here hu)
    ((dist_comm ..).trans eq)
  linarith only [hr,rad,h,lip u hu eq.le]

/-- A whole-ball list for a full domain. The support branch need only be
Lipschitz when present. The table still has the unused slot otherwise. -/
theorem listed (vis : Views S view x ρ) (hr : 0 < r)
    (width : 10^6*S.a ≤ 1/10*(r/10^11/8)) (hk : 0 < κ) (tiny : κ ≤ 1/10^6)
    (rad : ρ ≤ r/10^58) (low : ℝ)
    (lip : M.ordinary = true → ∀ y, |M.L (view y) - M.L (view x)| ≤ ρ) :
    Listed x (r/10^56) (r/m) (ρ/κ) slots.used
      (fun a y => M.offer hm slots κ low a (view y)) (6*(generations (1/10)+1)+2) := by
  have pos := dist_nonneg.trans (vis.within x)
  have room := slope_room hk tiny pos
  have cones := vis.cones M.interp width hr hk tiny (by linarith only [hr])
    (by linarith only [hr]) rad hm slots.cone (M.c + 5*r/10^10) false slots.atomName
  have height := slots.toSlots.heightList vis hr hk hm (E := r/10^11) (by linarith only [hr])
    (by linarith only [hr]) low M.c
  have newSlot : Disjoint slots.support {slots.ordered} :=
    Set.disjoint_singleton_right.mpr slots.reserve
  have fresh : Disjoint (Set.range slots.cone) {slots.ordered} :=
    newSlot.mono_left Set.subset_union_left
  have independent : Disjoint {slots.height} (Set.range slots.cone ∪ {slots.ordered}) :=
    Set.disjoint_union_right.mpr
      ⟨slots.toSlots.disjoint.symm,newSlot.mono_left Set.subset_union_right⟩
  cases isOrdinary : M.ordinary
  · have list := height.lower cones slots.toSlots.disjoint.symm
    simp only [offer, isOrdinary, Bool.false_eq_true, ↓reduceIte]
    refine list.reserve ?_ (by omega)
    rw [Set.union_comm]
    exact Set.subset_union_left
  · have ordered := grid_list hr hm (E := r/10^11) (by linarith only [hr])
      (by linarith only [hr]) (fun y => M.orderedBase (view y)) x slots.orderedName
      slots.ordered (κ := κ) (ρ := ρ) (by
        intro y
        dsimp only [orderedBase]
        rw [add_sub_add_left_eq_sub,← mul_sub,sub_sub_sub_cancel_right,abs_mul,
          abs_of_pos (by norm_num : (0:ℝ) < 4)]
        linarith only [lip isOrdinary y,pos,room])
    have list := height.lower (cones.lower ordered fresh) independent
    simp only [offer, isOrdinary, ↓reduceIte]
    refine list.reserve ?_ (by omega)
    rw [← Set.union_assoc,Set.union_comm {slots.height}]
    exact Set.Subset.refl _

#print axioms create
#print axioms formula
#print axioms inactive_near
#print axioms edge
#print axioms ends
#print axioms crossing
#print axioms listed
end SecondaryClip
end Root.Contour.Region
end GNRS.Column
