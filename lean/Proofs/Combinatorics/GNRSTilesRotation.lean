import Proofs.Combinatorics.GNRSTilesSurface
import Proofs.Combinatorics.GNRSRoundCircuit

/-!
# Prescribed circuits of the capped and uncapped tilings

The same vertex type is used for each original label. In the
capped graph use the left injection for old labels and the right
injection for the poles.
-/

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph List Disc Depth Depth.Strip

universe u
variable {V : Type u} {G H : SimpleGraph V}
  {L M N W U O X Y : List V} {a b c d x y e f : V}
  {S T : Set V} {F : Set (List V)}

theorem Disk.circuit (D : Disk G S L) : Round.Circuit G L :=
  ⟨D.nd,D.long,fun _ _ e => D.boundary (.inl e)⟩

theorem Ring.circuit (D : Ring G S L M) : Round.Circuit G L :=
  ⟨D.separate.first,D.separate.long,fun _ _ e => D.boundary (.inl e)⟩

/-- The first boundary is the lower side and the second the
upper side. All four corner sites remain on those circuits. -/
theorem Ring.circuits (D : Ring G S L M) :
    Round.Circuit G L ∧ Round.Circuit G M ∧ Disjoint (nodes L) (nodes M) :=
  ⟨D.circuit,D.swap.circuit,D.separate.apart⟩

variable {q : ℕ} {R : Fin q → List V}

/-- Each old circuit remains a circuit with the new poles. -/
theorem on_cap (C : Round.Circuit G L) (R : Fin q → List V) :
    Round.Circuit (capped G R) (L.map Sum.inl) := by
  refine ⟨C.nd.map Sum.inl_injective,by simpa using C.long,?_⟩
  intro x y e
  obtain ⟨x,y,h,rfl,rfl⟩ := e.of_map
  exact C.edge h

theorem Ring.capped_circuits (D : Ring G S L M) :
    Round.Circuit (capped G (rims L M)) (L.map Sum.inl) ∧
    Round.Circuit (capped G (rims L M)) (M.map Sum.inl) :=
  ⟨on_cap D.circuit _,on_cap D.swap.circuit _⟩

variable [Fintype V]

theorem Disk.rotation (D : Disk G S L) : Nonempty (Column.Rotation G) :=
  Column.rotation_of_excluded (uncapped D.planar)

theorem Ring.rotation (D : Ring G S L M) : Nonempty (Column.Rotation G) :=
  Column.rotation_of_excluded (uncapped D.planar)

theorem Ring.capped_rotation (D : Ring G S L M) :
    Nonempty (Column.Rotation (capped G (rims L M))) :=
  Column.rotation_of_excluded D.planar

#print axioms Disk.circuit
#print axioms Ring.circuit
#print axioms Ring.circuits
#print axioms on_cap
#print axioms Ring.capped_circuits
#print axioms Disk.rotation
#print axioms Ring.rotation
#print axioms Ring.capped_rotation

end GNRS.Tiles
