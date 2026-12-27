import Proofs.Combinatorics.GNRSChordRim

/-!
# Direct and paired jumps in a ladder

A jump may join the two designated slots of one block directly.
Alternatively, two jumps run to a distant part of the rim, where
their far endpoints can be joined by a closed interval. These
intervals must be disjoint and avoid the two active bank intervals.
The far endpoints may occur in either order.
-/

namespace GNRS.Chord
open SimpleGraph Bend Grid.Route

variable {n h q : ℕ} {V : Type*} {G : SimpleGraph V} {M : Family n}
  {o : Fin n} {f : Bool} (A : Annulus G M h) (S : JumpBlocks M o f q)

/-- Direct jumps give the required contacts without exterior vertices. -/
theorem direct_bridges
    (direct : ∀ i < q, ∃ x z, slot S (4*i) x ∧ slot S (4*i+2) z ∧
      ({x,z} : Bend.Chord n) ∈ M) :
    S.Bridges A (fun _ ↦ ∅) where
  link i hi := by
    obtain ⟨x, z, hx, hz, jump⟩ := direct i hi
    exact Or.inl ((A.chord jump).mono
      (slot_sub A S (by omega) hx) (slot_sub A S (by omega) hz))
  dis _ _ _ _ _ := disjoint_bot_left
  off _ _ _ _ _ _ := ⟨disjoint_bot_left, disjoint_bot_left⟩

/-- Turn two jumps per block into a single connection by reserving the
rim interval between their distant endpoints. -/
theorem remote_bridges (u v : ℕ → Fin n)
    (jump : ∀ i < q, ∃ x z, slot S (4*i) x ∧ slot S (4*i+2) z ∧
      ({x,u i} : Bend.Chord n) ∈ M ∧ ({z,v i} : Bend.Chord n) ∈ M)
    (apart : ∀ i j, i < q → j < q → i ≠ j →
      Disjoint (arc o (u i) (v i)) (arc o (u j) (v j)))
    (off : ∀ i < q, Disjoint (arc o (u i) (v i)) (arc o (S.X.mark 0) (S.X.mark (4*q-1))) ∧
      Disjoint (arc o (u i) (v i)) (arc o (S.Y.mark 0) (S.Y.mark (4*q-1)))) :
    S.Bridges A (fun i ↦ rim A (arc o (u i) (v i))) where
  link i hi := by
    obtain ⟨x, z, hx, hz, e, e'⟩ := jump i hi
    exact Or.inr ⟨rim_arc A o (u i) (v i),
      (A.chord e).mono (slot_sub A S (by omega) hx) (sub_rim A (arc_left _ _ _)),
      (A.chord e').symm.mono (sub_rim A (arc_right _ _ _)) (slot_sub A S (by omega) hz)⟩
  dis i j hi hj ne := rim_disjoint A (apart i j hi hj ne)
  off i j r hi hj hr :=
    ⟨rim_off A S.X hj hr (off i hi).1, rim_off A S.Y hj hr (off i hi).2⟩

#print axioms direct_bridges
#print axioms remote_bridges

end GNRS.Chord
