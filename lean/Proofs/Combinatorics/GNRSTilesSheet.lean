import Proofs.Combinatorics.GNRSTilesSystem
import Proofs.Combinatorics.GNRSRoundAnnulus

/-!
# Sliding from a disk to an inner disk

Use the directed difference of two planar sheets.
-/

noncomputable section
open scoped Classical
namespace GNRS.Round
open SimpleGraph Disc Column Set Depth Depth.Surface

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {D : Rotation G}
  {x y z a b c d u v : V} {L M N O P Q W U X Y : List V} {A B S T : Set V}

namespace Sheet
variable {C : Sheet D S L} {H : Sheet D S O} {E : Sheet D S M} {F : Sheet D S N}

theorem Split.nested (s : C.Split H E F) : H.arrows ⊆ C.arrows := by
  rintro ⟨x,y⟩ p
  obtain ⟨e,u,v,h⟩ := H.arrow_iff.mp p
  refine C.arrow_iff.mpr ⟨e,u,v,?_⟩
  have := s u v e
  have := C.dichotomy u e
  have := E.dichotomy u e
  have := F.dichotomy u e
  omega

theorem inside_edge (sub : H.arrows ⊆ C.arrows)
    (hx : x ∈ H.face) (hy : y ∈ H.face) (e : H.graph.Adj x y) :
    C.graph.Adj x y := by
  have p : (Tiles.tile H.graph H.face O).Adj x y := by
    rw [H.tile]
    exact ⟨e,hx,hy⟩
  have q := C.tile_iff.mpr ((H.tile_iff.mp p).imp (@sub _) (@sub _))
  rw [C.tile] at q
  exact q.1

theorem collar (sub : H.arrows ⊆ C.arrows)
    (ring : Tiles.Ring (C.strip H) (C.zone H) L O) :
    Collar C.graph C.face L (C.strip H) (C.zone H) O H.graph H.face := by
  have le := C.arrows_sub H sub
  refine ⟨ring,?_,?_,?_⟩
  · refine Set.Subset.antisymm (Set.union_subset Set.sdiff_subset le) ?_
    intro x hx
    by_cases t : x ∈ H.face
    · exact .inr t
    exact .inl ⟨hx,fun m => t m.1⟩
  · ext x
    exact ⟨fun ⟨u,v⟩ => by_contra fun w => u.2 ⟨v,w⟩,fun h =>
      ⟨⟨le (H.rim h),fun m => m.2 h⟩,H.rim h⟩⟩
  intro x hx y hy e
  by_cases t : (Tiles.tile H.graph H.face O).Adj x y
  · rw [H.tile] at t
    exact .inr ⟨t.2.1,t.2.2,t.1⟩
  refine .inl ((C.strip_iff H ring.separate.apart).mpr ⟨?_,.inl t⟩)
  rw [C.tile]
  exact ⟨e,hx,hy⟩

theorem Cuts.collar (r : C.Cuts H a b c d U W X Y P Q)
    (s : C.Split H r.sheet r.flip.sheet) (conn : Tiles.Biconnected G S) :
    Collar C.graph C.face L (C.strip H) (C.zone H) O H.graph H.face :=
  Sheet.collar s.nested (r.ring s conn).1

#print axioms Split.nested
#print axioms inside_edge
#print axioms collar
#print axioms Cuts.collar

end Sheet
end GNRS.Round
