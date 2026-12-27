import Proofs.Combinatorics.GNRSChordBlocks

/-!
# Rim sites in a block of four rungs

The two slots at a rung include its marks and stop immediately before
the next marks. Distant contacts are paired by closed intervals in
the fixed clockwise order, independently of the orientation of the
second bank.
-/

namespace GNRS.Chord
open SimpleGraph Bend Grid.Route

variable {n q : ℕ} {M : Family n} {o : Fin n} {f : Bool}

/-- A site in the strip following either endpoint of rung `j`.
Only applied when there is a next rung. -/
def slot (S : JumpBlocks M o f q) (j : ℕ) (z : Fin n) : Prop :=
  (clock o (S.X.mark j) ≤ clock o z ∧ clock o z < clock o (S.X.mark (j+1))) ∨
  (coord o f (S.Y.mark j) ≤ coord o f z ∧ coord o f z < coord o f (S.Y.mark (j+1)))

/-- The closed interval joining two sites, without crossing the cut. -/
def arc (o u v : Fin n) : Set (Fin n) :=
  {z | min (clock o u) (clock o v) ≤ clock o z ∧
    clock o z ≤ max (clock o u) (clock o v)}

lemma arc_left (o u v : Fin n) : u ∈ arc o u v :=
  ⟨min_le_left _ _, le_max_left _ _⟩

lemma arc_right (o u v : Fin n) : v ∈ arc o u v :=
  ⟨min_le_right _ _, le_max_right _ _⟩

lemma arc_comm (o u v : Fin n) : arc o u v = arc o v u := by
  unfold arc
  rw [min_comm, max_comm]

#print axioms slot
#print axioms arc
#print axioms arc_left
#print axioms arc_right
#print axioms arc_comm

end GNRS.Chord
