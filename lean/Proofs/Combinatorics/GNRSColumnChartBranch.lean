import Proofs.Combinatorics.GNRSColumnChartRecord
import Proofs.Combinatorics.GNRSColumnChartSecondary

/-!
# Reading interpolation and height winners as chart records

The tags carry the *global* interpolation name, including its node.
All inherited copies of an atom have one intercept and one source by
the interpolation theorem. The conversion below absorbs the intercept
into the offset. Its two possible distance signs and the orientation of
the comparison determine the new orientation. This also handles the
negative interpolation in the shallow secondary branch.
-/

noncomputable section
open scoped Classical
namespace GNRS.Column.Root.Contour.Region
open SimpleGraph Interpolation Separation Competition

variable {V I W W' : Type*} {G : SimpleGraph V} {l : V → V → ℝ} {o : V}
  {R : Root G l o} {D : R.Contour} {J : Set ℝ} {S : Region D J}
  {r κ s : ℝ} {m : ℕ} {A : Data S.Point}

/-- Group-local name of the branch attaining a proposal. -/
inductive Branch (R : Root G l o)
  | spatial (a : Interpolation.Name × Set R.Index)
  | height
  | ordered

/-- Replace abstract chart tags without changing any of the random
addresses read by the proposal. -/
def Slots.tag (slots : Slots A I W m) (f : Branch R → W') : Slots A I W' m where
  cone := slots.cone
  height := slots.height
  fresh := slots.fresh
  atomName _ d := f (.spatial d)
  rampName _ := f .height

def SecondarySlots.tag (slots : SecondarySlots A I W m) (f : Branch R → W') :
    SecondarySlots A I W' m where
  toSlots := slots.toSlots.tag f
  ordered := slots.ordered
  reserve := slots.reserve
  orderedName _ := f .ordered

variable [Fintype V]

/-- A finite set independent of the mesh and the table. -/
def branches (A : Data S.Point) : Set (Branch R) :=
  insert .height (insert .ordered (Branch.spatial '' (finite_names A).choose))

lemma branches_finite (A : Data S.Point) : (branches A).Finite :=
  (((finite_names A).choose_spec.1.image Branch.spatial).insert _).insert _

lemma branches_mem (A : Data S.Point) (hm : 0 < m) (a : Table A m) (x : S.Point) :
    Branch.spatial (label A hm a x) ∈ branches A :=
  .inr (.inr ⟨_,(finite_names A).choose_spec.2 hm a x,rfl⟩)

/-- The physical value of a field in the comparison orientation. -/
def physical (offset : ℝ) (τ : Bool) (κ t : ℝ) : ℝ :=
  offset + withSign τ (κ * t)

/-- A raw comparison with sign σ and additive term c. The new base is
a positive point-source distance regardless of these two orientations. -/
def coneRecord (A : Data S.Point) (closed : IsClosed J) (interval : Set.OrdConnected J)
    (hm : 0 < m) (a : Table A m) (κ offset : ℝ) (τ : Bool)
    (c : ℝ) (σ : Bool) (d : Interpolation.Name × Set R.Index) : Record D :=
  let z := source A d
  let dir := if σ then τ else !τ
  .spatial ⟨J,closed,interval,.cone z.col z.ht S.B z.mem (S.band.pos.trans S.room),
    physical offset τ κ (c + withSign σ (intercept A hm a d)),
    if sign d.1 = 1 then dir else !dir⟩

variable (closed : IsClosed J) (interval : Set.OrdConnected J)
  (hm : 0 < m) (a : Table A m) (offset : ℝ) (τ : Bool) (c : ℝ) (σ : Bool)

lemma cone_allowed (x : S.Point) (d : Interpolation.Name × Set R.Index) (can : Bool) :
    (coneRecord A closed interval hm a κ offset τ c σ d).Allowed can s (x.col,x.ht) :=
  ⟨x.mem,trivial,fun h => (Bool.false_ne_true h).elim⟩

lemma cone_value (x : S.Point) :
    (coneRecord A closed interval hm a κ offset τ c σ (label A hm a x)).value κ (x.col,x.ht) =
      physical offset τ κ (c + withSign σ (Q A hm a x)) := by
  rw [formula hm a x]
  generalize label A hm a x = d
  change physical offset τ κ (c + withSign σ (intercept A hm a d)) +
    withSign (if sign d.1 = 1 then (if σ then τ else !τ) else !(if σ then τ else !τ))
      (κ * dist (source A d) x) = _
  rcases sign_cases d.1 with h|h <;> cases τ <;> cases σ <;>
    norm_num [physical,withSign,h] <;> ring

/-- The same noisy shield gives the script on its entire winning set. -/
def heightRecord (D : R.Contour) (r κ low offset : ℝ) (τ : Bool) (c δ : ℝ) : Record D :=
  .height (shieldBranch offset (κ * (c - r + δ)) low (κ * 10^6 * r) τ)

lemma height_value (hk : 0 < κ) (low δ : ℝ) (x : S.Point) :
    (heightRecord D r κ low offset τ c δ).value κ (x.col,x.ht) =
      physical offset τ κ (ramp r κ low c x.ht + δ) := by
  rw [physical,ramp_record hk]
  rfl

/-- Reading the tagged branch returns the physical threshold before
any height rebase as well as the exact metadata of the next state. -/
def Realized (A : Data S.Point) (tag : Branch R → W) (read : Branch R → Record D)
    (κ offset : ℝ) (τ can : Bool) (s : ℝ) (x : S.Point) (p : ℝ × W) : Prop :=
  ∃ b ∈ branches A, p.2 = tag b ∧ (read b).Allowed can s (x.col,x.ht) ∧
    (read b).value κ (x.col,x.ht) = physical offset τ κ p.1

lemma Realized.lower {tag : Branch R → W} {read : Branch R → Record D}
    {offset : ℝ} {τ can : Bool} {x : S.Point} {p q : ℝ × W}
    (hp : Realized A tag read κ offset τ can s x p)
    (hq : Realized A tag read κ offset τ can s x q) :
    Realized A tag read κ offset τ can s x (Competition.lower p q) := by
  unfold Competition.lower
  split
  · exact hp
  · exact hq

#print axioms Slots.tag
#print axioms SecondarySlots.tag
#print axioms branches_finite
#print axioms branches_mem
#print axioms cone_allowed
#print axioms cone_value
#print axioms height_value
#print axioms Realized.lower
end GNRS.Column.Root.Contour.Region
