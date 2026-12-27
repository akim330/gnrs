import Proofs.Combinatorics.GNRSColumnChartRead
import Proofs.Combinatorics.GNRSColumnChartSecondaryLaw
import Proofs.Combinatorics.GNRSColumnGeometrySupport

/-!
# Simultaneous proposals in one band component

The two batches are fixed before drawing the table. Each proposal
stores its old identifier and has a common old chart throughout the
required neighborhood. There is no constraint between distant groups
on the chart that they use. The two updates compare values in their
own raw orientation, then return to the old threshold coordinates.
-/

noncomputable section
open scoped Classical
namespace GNRS.Column.Root.Contour
open SimpleGraph Interpolation Separation Competition

variable {V I B : Type*} [Fintype V] {G : SimpleGraph V} {l : V → V → ℝ} {o : V}
  {R : Root G l o} {D : R.Contour} {J : Set ℝ} {S : Region D J}
  {r κ s low : ℝ} {m : ℕ} {F : Plane (R.Index × ℝ)}

namespace Model
variable (M : Model D)

/-- Undo the possible reversal of an old ordered comparison. -/
def direction (σ : Bool) : Bool := if M.sense σ then M.orientation else !M.orientation

lemma physical_comparison (σ : Bool) (x : R.Index × ℝ) :
    Region.physical M.offset (M.direction σ) κ (M.comparison σ x) = M.field κ x := by
  unfold direction comparison Region.physical field
  cases M.sense σ <;> cases M.orientation <;> simp [withSign]

lemma ordinary_direction (h : M.base.isOrdered = false) (σ : Bool) :
    M.direction σ = M.orientation := by simp [direction,sense,h]

lemma ordinary_comparison (h : M.base.isOrdered = false) (σ : Bool) :
    M.comparison σ = M.raw := by funext x; simp [comparison,sense,h,withSign]

#print axioms physical_comparison
#print axioms ordinary_direction
#print axioms ordinary_comparison
end Model

namespace Region

/-- Data of the kept available broad cells within one component.
The draw slots are untagged. We give the winners injective names when
making the actual update. -/
structure MainBatch (A : Valid D κ r false F) (S : Region D J) (B I : Type*) (m : ℕ)
    (low : ℝ) where
  band : J = Set.Icc low (low + κ*10^6*r)
  hm : 0 < m
  clip : B → MainClip S r
  slots : ∀ b, Slots (clip b).A I Unit m
  key : B → GNRS.Column.Mark
  disjoint : ∀ b c, b ≠ c → Disjoint (clip b).C (clip c).C
  eligible : ∀ b (x : S.Point), x.col ∈ (clip b).C →
    S.Here x.col ∧ F.name (x.col,x.ht) = key b ∧
      F.common D.links.metric (x.col,x.ht) r ∧
      (clip b).s x = (A.model (key b)).raw (x.col,x.ht)

/-- All admitted kept groups contributing proposals to one narrow
component. The target and identifier of each group can be shared with
other components. The packing witnesses are needed only for probability. -/
structure SecondaryBatch (A : Valid D κ r true F) (S : Region D J) (B I : Type*) (m : ℕ)
    (low : ℝ) where
  band : J = Set.Icc low (low + κ*10^6*r)
  hm : 0 < m
  σ : Bool
  clip : B → SecondaryClip S r
  slots : ∀ b, SecondarySlots (clip b).A I Unit m
  key : B → GNRS.Column.Mark
  target : B → R.Index × ℝ
  independent : ∀ b c, b ≠ c → Disjoint (slots b).used (slots c).used
  boundary : ∀ b, (clip b).Boundary
  eligible : ∀ b (x : S.Point), S.Here x.col → (clip b).domain x →
    F.name (x.col,x.ht) = key b ∧ F.common D.links.metric (x.col,x.ht) r ∧
      (clip b).old x = (A.model (key b)).comparison σ (x.col,x.ht) ∧
      |(clip b).c - (clip b).old x| ≤ r/2 ∧
      ((clip b).ordinary = true →
        (clip b).L x = (A.model (key b)).supportAt (target b) (x.col,x.ht))

end Region
end GNRS.Column.Root.Contour
