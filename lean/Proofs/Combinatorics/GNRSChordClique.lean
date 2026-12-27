import Proofs.Combinatorics.GNRSChordBridge
import Proofs.Combinatorics.GNRSChordGadget

/-!
# Clique minors from separated jumps

The two cases use the same four-rung construction. Pairing two
jumps through a reserved interval of the rim does not cost any
extra radial layers.
-/

namespace GNRS.Chord
open SimpleGraph Bend

variable {n h q t : ℕ} {V : Type*} {G : SimpleGraph V} {M : Family n}
  {o : Fin n} {f : Bool} (A : Annulus G M h) (S : JumpBlocks M o f q)
include A

/-- A jump between the two designated slots of each block suffices. -/
theorem direct_clique
    (direct : ∀ i < q, ∃ x z, slot S (4*i) x ∧ slot S (4*i+2) z ∧
      ({x,z} : Bend.Chord n) ∈ M)
    (room : t+1 ≤ h) (wide : PairGrid.needed t ≤ q) :
    Problem.Minor (⊤ : SimpleGraph (Fin t)) G :=
  A.jump_clique S (direct_bridges A S direct) room wide

/-- The two slots may instead have separate jumps to the same reserved
rim interval. Different blocks must use disjoint intervals. -/
theorem remote_clique (u v : ℕ → Fin n)
    (jump : ∀ i < q, ∃ x z, slot S (4*i) x ∧ slot S (4*i+2) z ∧
      ({x,u i} : Bend.Chord n) ∈ M ∧ ({z,v i} : Bend.Chord n) ∈ M)
    (apart : ∀ i j, i < q → j < q → i ≠ j →
      Disjoint (arc o (u i) (v i)) (arc o (u j) (v j)))
    (off : ∀ i < q, Disjoint (arc o (u i) (v i)) (arc o (S.X.mark 0) (S.X.mark (4*q-1))) ∧
      Disjoint (arc o (u i) (v i)) (arc o (S.Y.mark 0) (S.Y.mark (4*q-1))))
    (room : t+1 ≤ h) (wide : PairGrid.needed t ≤ q) :
    Problem.Minor (⊤ : SimpleGraph (Fin t)) G :=
  A.jump_clique S (remote_bridges A S u v jump apart off) room wide

#print axioms direct_clique
#print axioms remote_clique

end GNRS.Chord
