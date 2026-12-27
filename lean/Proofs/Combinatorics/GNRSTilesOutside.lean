import Proofs.Combinatorics.GNRSTilesSheet

/-!
# Moving the inner rim outwards

Use the same annulus with its boundary roles exchanged. Writing
the complement sheet with the opposite sign keeps its incidences
at each rim vertex and changes the side of every interior edge.
-/

noncomputable section
open scoped Classical
namespace GNRS.Round
open SimpleGraph Disc Column Set Depth Depth.Surface

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {D : Rotation G}
  {x y z a b c d u v : V} {L M N O P Q W U X Y : List V} {A B S T : Set V}

namespace Sheet
variable (C : Sheet D S L) (H : Sheet D S O)

/-- The other closed side uses the same circuit and indexing. -/
def back : Sheet D S L where
  conn := C.conn
  circuit := C.circuit
  inside := C.inside
  idx := C.idx
  sign := -C.sign
  unit := by have := C.unit; omega

theorem back_mem (hx : x ∈ S) : x ∈ C.back.face ↔ x ∉ C.face ∨ x ∈ L := by
  constructor
  · rintro ⟨_,r|r⟩
    · exact .inr r
    by_cases h : x ∈ L
    · exact .inr h
    left
    intro t
    have := C.height t h
    change C.idx.height x = -C.sign at r
    have := C.unit
    omega
  rintro (u|v)
  · exact ⟨hx,.inr (C.outside hx u)⟩
  exact C.back.rim v

theorem back_edge (hx : x ∈ S) (e : G.Adj x y) :
    C.back.graph.Adj x y ↔ ¬C.graph.Adj x y ∨ Border L x y := by
  by_cases b : Border L x y
  · exact iff_of_true (C.back.boundary b) (.inr b)
  have := C.regular hx e b
  have := C.unit
  change G.Adj x y ∧ (Border L x y ∨ C.idx.color x y = -C.sign) ↔
    ¬(G.Adj x y ∧ (Border L x y ∨ C.idx.color x y = C.sign)) ∨ Border L x y
  simp only [b,e,true_and,false_or,or_false]
  omega

variable {C H} (sub : H.arrows ⊆ C.arrows) (ring : Tiles.Ring (C.strip H) (C.zone H) L O)
include sub ring

theorem outside_clear : Disjoint C.back.face H.face := by
  refine Set.disjoint_left.mpr ?_
  intro x u v
  have hx := ((C.back_mem v.1).mp u).resolve_left (not_not.mpr (C.arrows_sub H sub v))
  exact Set.disjoint_left.mp ring.separate.apart hx (C.edge_contact H sub v hx)

theorem outside_edge (hx : x ∈ C.back.face) (_hy : y ∈ C.back.face)
    (e : C.back.graph.Adj x y) : H.back.graph.Adj x y := by
  apply (H.back_edge hx.1 e.1).mpr
  exact .inl fun q => Set.disjoint_left.mp (outside_clear sub ring) hx (H.interior hx.1 q)

theorem outside_collar :
    Collar H.back.graph H.back.face O (C.strip H) (C.zone H) L C.back.graph C.back.face := by
  have clear := Set.disjoint_left.mp (outside_clear sub ring)
  refine ⟨ring.swap,?_,?_,?_⟩
  · ext x
    constructor
    · rintro (p|p)
      · exact (H.back_mem p.1.1).mpr (by by_contra h; push Not at h; exact p.2 h)
      exact (H.back_mem p.1).mpr (.inl (clear p))
    intro m
    by_cases q : x ∈ C.back.face
    · exact .inr q
    exact .inl ⟨by_contra fun t => q ((C.back_mem m.1).mpr (.inl t)),
      fun r => ((H.back_mem m.1).mp m).elim (· r.1) r.2⟩
  · ext x
    exact ⟨fun ⟨p,q⟩ => ((C.back_mem p.1.1).mp q).resolve_left (not_not.mpr p.1),
      fun h => ⟨ring.inside h,C.back.rim h⟩⟩
  intro x hx y hy e
  by_cases m : C.back.graph.Adj x y
  · exact .inr ⟨C.back.interior hx.1 m,C.back.interior hy.1 m.symm,m⟩
  have k : C.graph.Adj x y := by_contra fun f => m ((C.back_edge hx.1 e.1).mpr (.inl f))
  apply Or.inl
  rw [C.strip_iff H ring.separate.apart,C.tile,H.tile]
  exact ⟨⟨k,C.interior hx.1 k,C.interior hy.1 k.symm⟩,
    ((H.back_edge hx.1 e.1).mp e).imp_left fun bad f => bad f.1⟩

omit sub ring in
theorem Cuts.outside_collar (r : C.Cuts H a b c d U W X Y P Q)
    (s : C.Split H r.sheet r.flip.sheet) (conn : Tiles.Biconnected G S) :
    Collar H.back.graph H.back.face O (C.strip H) (C.zone H) L C.back.graph C.back.face :=
  Sheet.outside_collar s.nested (r.ring s conn).1

#print axioms back
#print axioms back_mem
#print axioms back_edge
#print axioms outside_clear
#print axioms outside_edge
#print axioms outside_collar
#print axioms Cuts.outside_collar

end Sheet
end GNRS.Round
