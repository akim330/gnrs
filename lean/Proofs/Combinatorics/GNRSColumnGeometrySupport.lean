import Proofs.Combinatorics.GNRSColumnChartModel

/-!
# Secondary comparison fields and their ordered supports

For an ordinary cone use its own source and the group's common target.
The minorant is defined on the entire original band, which can contain
several components of the current narrow band.
-/

noncomputable section
namespace GNRS.Column.Root.Contour
open SimpleGraph

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {l : V → V → ℝ} {o : V}
  {R : Root G l o} {D : R.Contour} {K : Set ℝ}
  {x y : R.Index × ℝ} {s : ℝ}

/-- A constant formula has zero support. The ordered case is unused. -/
def Base.supportAt (B : Base D K) (w z : R.Index × ℝ) :=
  match B with
  | .cone i h cap _ _ => D.support K i w.1 h cap z.1 z.2
  | _ => 0

namespace Model
variable (M : Model D)

/-- Only a previously ordered formula uses the current sign. -/
def sense (σ : Bool) := if M.base.isOrdered then σ else true

/-- Evaluate in physical length units, before threshold conversion. -/
def comparison (σ : Bool) (z : R.Index × ℝ) := withSign (M.sense σ) (M.raw z)

def supportAt (w z : R.Index × ℝ) := M.base.supportAt w z

lemma comparison_diff (σ : Bool) (x y : R.Index × ℝ) :
    |M.comparison σ x - M.comparison σ y| = |M.raw x - M.raw y| := by
  unfold comparison
  cases M.sense σ <;> simp [withSign]
  rw [show -M.raw x + M.raw y = -(M.raw x - M.raw y) by ring,abs_neg]

lemma comparison_slope (σ : Bool)
    (p : D.links.Travel M.band x.1 x.2 y.1 y.2 s) :
    |M.comparison σ y - M.comparison σ x| ≤ 5*s := by
  rw [M.comparison_diff]
  exact M.base.slope p

lemma support_le (σ : Bool) (ordinary : M.base.isOrdered = false) (w z : R.Index × ℝ) :
    M.supportAt w z ≤ M.comparison σ z := by
  simp only [supportAt,comparison,sense,ordinary,Bool.false_eq_true,ite_false,
    withSign,ite_true,raw]
  cases e : M.base with
  | zero => exact le_rfl
  | cone i h cap hh hp => exact D.dominated
  | ordered arc steps => rw [e] at ordinary; contradiction

lemma support_eq (σ : Bool) (ordinary : M.base.isOrdered = false) (w : R.Index × ℝ) :
    M.supportAt w w = M.comparison σ w := by
  simp only [supportAt,comparison,sense,ordinary,Bool.false_eq_true,ite_false,
    withSign,ite_true,raw]
  cases e : M.base with
  | zero => exact rfl
  | cone i h cap hh hp => exact D.at_target
  | ordered arc steps => rw [e] at ordinary; contradiction

/-- Realize four times the support as an arc on the original band.
A constant support needs no designated source. -/
theorem support_arc (w : R.Index × ℝ) :
    ∃ arc : D.Arc M.band, ∀ z : R.Index × ℝ, arc.field z.1 z.2 = 4 * M.supportAt w z := by
  let zero : D.Arc M.band :=
    ⟨w.1,w.1,fun _ _ => 0,fun _ _ _ _ _ => by simp,
      fun _ _ _ _ _ => rfl,fun _ _ _ => le_rfl,fun _ _ _ _ _ => le_rfl⟩
  unfold supportAt
  cases M.base with
  | zero => exact ⟨zero,fun z => (mul_zero (4 : ℝ)).symm⟩
  | ordered => exact ⟨zero,fun z => (mul_zero (4 : ℝ)).symm⟩
  | cone i h cap hh hp => exact ⟨Arc.fromSupport D i w.1 h cap 0 hh,fun _ => zero_add _⟩

/-- Divide the ordered arc's variation bound by four. -/
lemma support_slope (w : R.Index × ℝ) (p : D.links.Travel M.band x.1 x.2 y.1 y.2 s) :
    |M.supportAt w y - M.supportAt w x| ≤ s := by
  obtain ⟨arc,eq⟩ := M.support_arc w
  have h := arc.travel p
  rw [eq y,eq x,← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)] at h
  linarith only [h]

#print axioms comparison_diff
#print axioms comparison_slope
#print axioms support_le
#print axioms support_eq
#print axioms support_arc
#print axioms support_slope

end Model
end GNRS.Column.Root.Contour
