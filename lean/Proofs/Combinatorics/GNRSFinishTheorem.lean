import Proofs.Combinatorics.GNRSFinishAdvance
import Proofs.Combinatorics.GNRSFinishStructure

/-!
# GNRS from the surgery step and the descent of the bounds

All constants are named here. For the excluded order t put p = 2t. Then
κ = 2p is the thickness of the recorded patterns, 2p² + 1 the number of
successive patterns, `PairGrid.needed p` the number of nested crosses
and J = `Chord.jumpBound p` the number of jumps. The separations satisfy
L J = 8 and L k = 2(k+1) L (k+1) for k < J, so L 0 is the largest. It is
the number of parallel chords at a split. The linkages to a deleted
vertex have order 2J - 1.

The number s of spare rows and the least number n₀ of columns are left
to the two hypotheses. `Stepping` and `Descent` are hypotheses in this
file. They are not proved here.
-/

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open Bend

universe u v

/-- The separations read backwards from the last one. -/
def spread (J : ℕ) : ℕ → ℕ
  | 0 => 8
  | i+1 => 2*(J-i) * spread J i

/-- The separation required of a leap with k jumps, for k at most J. -/
def separation (J k : ℕ) : ℕ := spread J (J-k)

theorem separation_last (J : ℕ) : separation J J = 8 := by
  rw [separation,Nat.sub_self,spread]

theorem separation_step {J k : ℕ} (h : k < J) :
    separation J k = 2*(k+1) * separation J (k+1) := by
  rw [separation,separation,show J-k = (J-(k+1))+1 by omega,spread,
    show J-(J-(k+1)) = k+1 by omega]

/-- The separations decrease up to J. -/
theorem separation_le {J k : ℕ} (h : k ≤ J) : separation J k ≤ separation J 0 := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    refine le_trans ?_ (ih (by omega))
    rw [separation_step (show k < J by omega)]
    exact Nat.le_mul_of_pos_left _ (by omega)

/-- The number of jumps excluded at order t. -/
def jumps (t : ℕ) : ℕ := Chord.jumpBound (t+t)

/-- The largest bounds at order t, with s spare rows. -/
def bounds (t s : ℕ) : Bounds where
  κ := 2*(t+t)
  s := s
  L := separation (jumps t)
  g := 2*((t+t)*(t+t))+1
  u := PairGrid.needed (t+t)
  k := jumps t

/-- The number of parallel chords kept at a split. -/
def chords (t : ℕ) : ℕ := separation (jumps t) 0

/-- The order of the linkages to a deleted vertex. -/
def links (t : ℕ) : ℕ := 2*jumps t - 1

/-- The spare rows needed by the clique exclusions alone. -/
def rowsBase (t : ℕ) : ℕ := 2*(t+t+1)+2

/-- The surgery step at the named constants. -/
def SteppingAt (t s : ℕ) : Prop := Stepping.{u} t (2*(t+t)) (chords t) (links t) s

/-- The descent of the bounds at the named constants. -/
def DescentAt (t s n₀ : ℕ) : Prop :=
  Descent.{u} (2*(t+t)) (chords t) (links t) s n₀ (2*((t+t)*(t+t))+1)
    (PairGrid.needed (t+t)) (jumps t) (separation (jumps t))

theorem bounds_valid {t s : ℕ} (hs : rowsBase t ≤ s) : (bounds t s).Valid t where
  thick := le_rfl
  rows := hs
  space := (separation_last _).ge
  genus := le_rfl
  cross := le_rfl
  jumps := le_rfl

theorem structureAt_of_step {t s n₀ : ℕ} (hs : rowsBase t ≤ s) (step : SteppingAt.{u} t s)
    (fall : DescentAt.{u} t s n₀) : Problem.StructureAt.{u} t := by
  have v := bounds_valid hs
  refine Advances.structureAt (c := bounds t s) ?_ v
  refine advances (ℓ := chords t) (h := links t) (n₀ := n₀) v ?_ step fall
  change 2*jumps t ≤ 2*jumps t - 1 + 1
  omega

/-- The unweighted structure theorem from the two open statements. -/
theorem structure_of_steps (h : ∀ t, 1 ≤ t → ∃ s n₀, rowsBase t ≤ s ∧
    SteppingAt.{u} t s ∧ DescentAt.{u} t s n₀) : Problem.StructureTheorem.{u} := by
  intro t
  rcases Nat.eq_zero_or_pos t with rfl | pos
  · exact structureAt_zero
  obtain ⟨s,n₀,hs,step,fall⟩ := h t pos
  exact structureAt_of_step hs step fall

/-- The GNRS conjecture from the two open statements. The choices of s
and n₀ may depend on t in any way. -/
theorem gnrs_of_steps (h : ∀ t, 1 ≤ t → ∃ s n₀, rowsBase t ≤ s ∧
    SteppingAt.{u} t s ∧ DescentAt.{u} t s n₀) : Problem.Conjecture.{u,v} :=
  Problem.gnrs_of_structure (structure_of_steps h)

/-- The same when the step is known for every number of spare rows and
the descent for all large ones. -/
theorem gnrs_of_large (step : ∀ t, 1 ≤ t → ∀ s, SteppingAt.{u} t s)
    (fall : ∀ t, 1 ≤ t → ∃ s₀, ∀ s, s₀ ≤ s → ∃ n₀, DescentAt.{u} t s n₀) :
    Problem.Conjecture.{u,v} := by
  apply gnrs_of_steps
  intro t pos
  obtain ⟨s₀,h⟩ := fall t pos
  obtain ⟨n₀,d⟩ := h (max s₀ (rowsBase t)) (le_max_left _ _)
  exact ⟨_,n₀,le_max_right _ _,step t pos _,d⟩

#print axioms separation_last
#print axioms separation_step
#print axioms separation_le
#print axioms bounds_valid
#print axioms structureAt_of_step
#print axioms structure_of_steps
#print axioms gnrs_of_steps
#print axioms gnrs_of_large

end GNRS.Tiles
