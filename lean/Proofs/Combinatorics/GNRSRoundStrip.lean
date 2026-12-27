import Proofs.Combinatorics.GNRSRoundZone
import Proofs.Combinatorics.GNRSTilesRing

/-!
# The exact graph of the annulus

Use the union of the two orientations of the directed difference.
Edges with both endpoints on the inner circuit need not all lie
on the same side. Only true steps of that circuit must be included
regardless of their side.
-/

noncomputable section
open scoped Classical
namespace GNRS.Round
open SimpleGraph Disc Column Set

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {D : Rotation G}
  {x y z a b c d u v : V} {L M N O P Q W : List V} {A B S T : Set V}

namespace Sheet
variable (C : Sheet D S L) (H : Sheet D S O) (E : Sheet D S M) (F : Sheet D S N)

/-- Discard the inner disk, preserving the edge in the other
direction if it still belongs to the annulus. -/
def strip : SimpleGraph V where
  Adj x y := (x,y) ∈ C.arrows \ H.arrows ∨ (y,x) ∈ C.arrows \ H.arrows
  symm := ⟨fun _ _ e => e.symm⟩
  loopless := ⟨fun _ e => (C.arrow_iff.mp (e.elim And.left And.left)).1.ne rfl⟩

lemma tile : Tiles.tile C.graph C.face L = Steiner.internal C.graph C.face := by
  ext x y
  rw [Tiles.tile_adj C.circuit.nd]
  exact or_iff_left_of_imp fun h => ⟨C.boundary h,C.rim h.left,C.rim h.right⟩

lemma tile_iff : (Tiles.tile C.graph C.face L).Adj x y ↔
    (x,y) ∈ C.arrows ∨ (y,x) ∈ C.arrows := by
  rw [C.tile]
  constructor
  · rintro ⟨e,m,n⟩
    by_cases u : Next L y x
    · exact .inr (C.forward_arrow u)
    exact .inl ⟨m,n,.inl e,u⟩
  rintro (⟨m,n,e,_⟩|⟨n,m,e,_⟩)
  · exact ⟨e.elim id (fun h => C.boundary (.inl h)),m,n⟩
  exact ⟨(e.elim id (fun h => C.boundary (.inl h))).symm,m,n⟩

lemma strip_sub : C.strip H ≤ Tiles.tile C.graph C.face L :=
  fun _ _ e => C.tile_iff.mpr (e.imp And.left And.left)

/-- Once the circuit steps are present in the outer graph,
a missing edge must be strictly inside the second circuit. -/
lemma strip_iff (sep : Disjoint (nodes L) (nodes O)) : (C.strip H).Adj x y ↔
    (Tiles.tile C.graph C.face L).Adj x y ∧
    (¬(Tiles.tile H.graph H.face O).Adj x y ∨ Depth.Border O x y) := by
  constructor
  · intro e
    refine ⟨C.strip_sub H e,or_iff_not_imp_left.mpr ?_⟩
    intro u
    have g := not_not.mp u
    rw [H.tile] at g
    have m : H.graph.Adj x y ∧ x ∈ H.face ∧ y ∈ H.face := g
    rcases e with t|t
    · by_contra bad
      exact t.2 ⟨m.2.1,m.2.2,.inl m.1,fun s => bad (.inr s)⟩
    by_contra bad
    exact t.2 ⟨m.2.2,m.2.1,.inl m.1.symm,fun s => bad (.inl s)⟩
  rintro ⟨m,no|b⟩
  · rw [H.tile_iff] at no
    exact (C.tile_iff.mp m).imp (fun p => ⟨p,fun h => no (.inl h)⟩)
      (fun p => ⟨p,fun h => no (.inr h)⟩)
  rw [C.tile] at m
  have e : C.graph.Adj x y ∧ x ∈ C.face ∧ y ∈ C.face := m
  have k : x ∉ L := fun u => Set.disjoint_left.mp sep u b.left
  rcases b with h|h
  · exact .inr ⟨⟨e.2.2,e.2.1,.inl e.1.symm,fun z => k z.left⟩,fun t => t.2.2.2 h⟩
  exact .inl ⟨⟨e.2.1,e.2.2,.inl e.1,fun z => k z.right⟩,fun t => t.2.2.2 h⟩

variable {C H E F}

theorem Split.tiles (s : C.Split H E F) :
    Tiles.tile E.graph E.face M ⊔ Tiles.tile F.graph F.face N = C.strip H := by
  ext x y
  rw [SimpleGraph.sup_adj,E.tile_iff,F.tile_iff]
  change _ ↔ (x,y) ∈ C.arrows \ H.arrows ∨ (y,x) ∈ C.arrows \ H.arrows
  rw [s.difference,Set.mem_union,Set.mem_union]
  tauto

#print axioms strip
#print axioms tile
#print axioms tile_iff
#print axioms strip_sub
#print axioms strip_iff
#print axioms Split.tiles

end Sheet
end GNRS.Round
