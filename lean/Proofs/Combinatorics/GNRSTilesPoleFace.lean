import Proofs.Combinatorics.GNRSTilesPoleTurn
import Proofs.Combinatorics.GNRSRoundDivide
import Proofs.Combinatorics.GNRSTilesBiconnected

/-!
# A prescribed facial boundary of a tiled annulus

The new rotation leaves every nonboundary edge on the opposite side.
Connectivity rules out any vertices on the chosen side away from
the rim. The resulting sheet has exactly the forward arrows.
-/

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph Disc Column Column.Spin Depth

universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {L M : List V}
  {x y z a b : V} {S T : Set V} {c d : V → V → ℤ}

namespace Pole

variable {D : Rotation G} (H : Round.Sheet D S L)
  (stop : ∀ x ∈ L, ∀ y, H.graph.Adj x y → Border L x y)
include stop

theorem face : H.face = nodes L := by
  refine Set.Subset.antisymm ?_ (fun _ m => H.rim m)
  intro x m
  obtain ⟨a,ha⟩ := Disc.inhabited H.circuit.connected
  refine Disc.propagate (P := fun i => i ∈ H.face → i ∈ L) H.conn
    (H.inside ha) (fun _ => ha) ?_ m.1 m
  intro i hi j _ e s t
  by_contra off
  have g := (H.off_edge t off e.symm).symm
  exact off (stop i (s (H.interior hi g)) j g).right

theorem arrows (x y : V) : (x,y) ∈ H.arrows ↔ Next L x y := by
  refine ⟨?_,H.forward_arrow⟩
  intro p
  have h : Arrow H.graph H.face L x y := p
  have r : x ∈ L := (face H stop).subset h.1
  have e := h.2.2.1.elim (stop x r y) (fun e => Or.inl e)
  exact e.resolve_right h.2.2.2

omit stop
variable {P : Rotation (cone G L)} (h : First P) (u : Round.Circuit G L)
  (conn : (G.induce S).Connected) (sub : nodes L ⊆ S)

def First.sheet (h : First P) (u : Round.Circuit G L)
    (conn : (G.induce S).Connected) (sub : nodes L ⊆ S) :
    Round.Sheet h.rotation S L where
  conn := conn
  circuit := u
  inside := sub
  idx := u.labeling h.rotation
  sign := ((circuit u).labeling P).height none
  unit := h.unit u _

theorem First.only_rim : ∀ x ∈ L, ∀ y, (h.sheet u conn sub).graph.Adj x y → Border L x y := by
  intro x hx y e
  obtain ⟨a,b,p,s⟩ := u.adjacent hx
  by_contra bad
  have eq := e.2.resolve_left bad
  let I := (circuit u).labeling P
  change (u.labeling h.rotation).color x y = I.height none at eq
  rw [Round.Indexing.at_vertex _ p s,h.turn u I p s bad] at eq
  have := h.unit u I
  omega

#print axioms face
#print axioms arrows
#print axioms First.sheet
#print axioms First.only_rim

end Pole

/-- A facial rotation for the first rim. Only connectivity is needed. -/
theorem Ring.facial (B : Ring G S L M) (conn : (G.induce S).Connected) :
    ∃ (D : Rotation G) (H : Round.Sheet D S L),
      H.face = nodes L ∧ ∀ x y, (x,y) ∈ H.arrows ↔ Next L x y := by
  obtain ⟨P⟩ := Column.rotation_of_excluded (Pole.planar B)
  let h := Pole.first P
  have stop := h.only_rim B.circuit conn B.inside
  exact ⟨h.rotation,h.sheet B.circuit conn B.inside,Pole.face _ stop,Pole.arrows _ stop⟩

/-- The second rim can likewise be made facial in any biconnected tiling. -/
theorem Ring.inner_facial (B : Ring G S L M) (conn : Biconnected G S) :
    ∃ (D : Rotation G) (H : Round.Sheet D S M),
      H.face = nodes M ∧
      ∀ x y, x ∈ S → y ∈ S → G.Adj x y → ((x,y) ∈ H.arrows ↔ Next M x y) := by
  obtain ⟨D,H,f,e⟩ := B.swap.facial conn.1
  exact ⟨D,H,f,fun x y _ _ _ => e x y⟩

#print axioms Ring.facial
#print axioms Ring.inner_facial

end GNRS.Tiles
