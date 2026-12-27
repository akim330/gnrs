import Proofs.Combinatorics.GNRSDepthSingle

/-!
# Cellular graphs are completed cores

The argument covers the empty graph componentwise, and gives an
explicit genus-zero witness whenever the graph is a singleton.
When there is an edge, retain the graph itself as host. No order
bound, extra apex, or positive lower bound on p is necessary.
-/

noncomputable section
open scoped Classical
namespace GNRS.Depth
open SimpleGraph Vortex

universe u
variable {V : Type u}

namespace Plain
variable {G : SimpleGraph V} {r g p w m : ℕ}


/-- Place the single-edge witness in the same universe as the input. -/
def liftEdge : (⊤ : SimpleGraph (Fin 2)) ≃g (⊤ : SimpleGraph (ULift.{u} (Fin 2))) where
  toEquiv := Equiv.ulift.symm
  map_rel_iff' := by
    intro x y
    exact Equiv.ulift.symm.injective.ne_iff

theorem isolated [Subsingleton V] (size : 2 ≤ w) : Completed g p w G := by
  let L : SimpleGraph (ULift.{u} (Fin 2)) := ⊤
  let D := relabel Single.drawing liftEdge.{u}
  have e : L.Adj (.up 0) (.up 1) := by
    show ULift.up (0 : Fin 2) ≠ ULift.up (1 : Fin 2)
    simp
  have h : Nonempty (Core L g p w) := of_edge D connected_top e (Nat.zero_le _)
    (euler Single.drawing liftEdge Single.euler_eq) size
  refine (completed_of_core h).subgraph (fun _ => ULift.up 0)
    (fun _ _ _ => Subsingleton.elim _ _) ?_
  exact fun x y edge => (edge.ne (Subsingleton.elim x y)).elim

/-- Core completion of a cellular graph for which no poles were given. -/
theorem cellular [Finite V] (D : FlagMap G (Fin r)) (conn : G.Connected) (le : m ≤ g)
    (eq : Nat.card V + Nat.card (D.faces ∅) + m = G.edgeSet.ncard + 2)
    (size : 2 ≤ w) : Completed g p w G := by
  rcases subsingleton_or_nontrivial V with inst | inst
  · exact isolated size
  obtain ⟨x⟩ := conn.nonempty
  obtain ⟨y,e⟩ := conn.preconnected.exists_adj_of_nontrivial x
  exact completed_of_core (of_edge D conn e le eq size)

#print axioms liftEdge
#print axioms isolated
#print axioms cellular

end Plain
end GNRS.Depth
