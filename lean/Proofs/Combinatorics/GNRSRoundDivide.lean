import Proofs.Combinatorics.GNRSRoundLinear

/-!
# Recovering the support of a polygon from its directed edges

Every off-rim vertex on the chosen side sees only edges of that
side. Hence a connected ambient support supplies access to this
rim, and outgoing arrows detect the support exactly.
-/

noncomputable section
open scoped Classical
namespace GNRS.Round
open SimpleGraph Disc Column Set

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {D : Rotation G}
  {x y z a b c d u v : V} {L M N O P Q W : List V} {A B S T : Set V}

namespace Sheet

variable (C : Sheet D S L)

lemma access : Access C.graph C.face (nodes L) := by
  intro x hx
  obtain ⟨a,ha⟩ := Disc.inhabited C.circuit.connected
  by_contra bad
  have h : Via C.graph C.face x a := by
    apply propagate (P := fun i => Via C.graph C.face x i) C.conn
      hx.1 (Via.refl _ hx) _ (C.inside ha)
    intro i _ j m e q
    have g := C.off_edge q.finish (fun f => bad ⟨i,f,q⟩) e
    exact q.step (C.interior m g.symm) g
  exact bad ⟨a,ha,h⟩

lemma step_off (hx : x ∈ C.face) (m : x ∉ L) (e : G.Adj x y) :
    C.count x y = 2 ∧ C.count y x = 2 := by
  have edge := C.off_edge hx m e
  exact ⟨C.both edge (fun r => m r.left),C.both edge.symm (fun r => m r.right)⟩

lemma step (m : x ∈ C.face) : ∃ y ∈ S, G.Adj x y ∧ C.count x y = 2 := by
  by_cases r : x ∈ L
  · obtain ⟨_,b,_,l⟩ := C.circuit.adjacent r
    exact ⟨b,C.inside l.right,C.circuit.edge l,C.forward l⟩
  obtain ⟨a,ha⟩ := Disc.inhabited C.circuit.connected
  by_contra h
  have eq : a = x := by
    apply propagate (P := fun i => i = x) C.conn m.1 rfl _ (C.inside ha)
    rintro i _ j hj e rfl
    exact (h ⟨_,hj,e,(C.step_off m r e).1⟩).elim
  exact r (eq ▸ (mem_nodes.mp ha))

lemma vertices : x ∈ C.face ↔ ∃ y, Arrow C.graph C.face L x y := by
  constructor
  · intro m
    obtain ⟨y,t,e,q⟩ := C.step m
    exact ⟨y,C.arrow_iff.mpr ⟨e,m.1,t,q⟩⟩
  rintro ⟨_,h⟩
  exact h.1

lemma forward_arrow (h : Next L x y) : Arrow C.graph C.face L x y :=
  C.arrow_iff.mpr ⟨C.circuit.edge h,C.inside h.left,C.inside h.right,C.forward h⟩

/-- The measure for induction, counting each interior edge twice. -/
def arrows : Set (V × V) := {e | Arrow C.graph C.face L e.1 e.2}

lemma arrows_nonempty : C.arrows.Nonempty := by
  obtain ⟨a,m⟩ := Disc.inhabited C.circuit.connected
  obtain ⟨y,h⟩ := C.vertices.mp (C.rim m)
  exact ⟨(a,y),h⟩

variable (E : Sheet D S M) (F : Sheet D S N)

/-- A partition of the directed edges. No restrictions on
overlap of the three rims are needed here. -/
def Divides : Prop :=
  ∀ ⦃x y⦄, x ∈ S → y ∈ S → G.Adj x y → C.count x y = E.count x y + F.count x y

variable {C E F} (cut : C.Divides E F)
include cut

lemma Divides.cover : C.arrows = E.arrows ∪ F.arrows := by
  ext ⟨x,y⟩
  change Arrow _ _ L x y ↔ Arrow _ _ M x y ∨ Arrow _ _ N x y
  rw [C.arrow_iff,E.arrow_iff,F.arrow_iff]
  constructor
  · rintro ⟨e,s,t,h⟩
    have eq := cut s t e
    have := E.dichotomy s e
    have := F.dichotomy s e
    by_cases r : E.count x y = 2
    · exact .inl ⟨e,s,t,r⟩
    exact .inr ⟨e,s,t,by omega⟩
  rintro (⟨e,s,t,h⟩|⟨e,s,t,h⟩) <;>
    exact ⟨e,s,t,by have := cut s t e; have := C.dichotomy s e
                    have := E.dichotomy s e; have := F.dichotomy s e; omega⟩

lemma Divides.disjoint : Disjoint E.arrows F.arrows := by
  refine Set.disjoint_left.mpr ?_
  rintro ⟨x,y⟩ u v
  obtain ⟨e,s,t,h⟩ := E.arrow_iff.mp u
  have := (F.arrow_iff.mp v).2.2.2
  have := C.dichotomy s e
  have := cut s t e
  omega

lemma Divides.union : C.face = E.face ∪ F.face := by
  ext x
  have step (H : List V) (J : Sheet D S H) :
      x ∈ J.face ↔ ∃ y, (x,y) ∈ J.arrows := J.vertices
  rw [step L C,cut.cover,Set.mem_union,step M E,step N F]
  simp only [Set.mem_union,exists_or]

lemma Divides.meet (hx : x ∈ E.face ∩ F.face) : x ∈ nodes M ∩ nodes N := by
  refine ⟨?_,?_⟩
  · by_contra m
    obtain ⟨y,t,e,h⟩ := F.step hx.2
    have l := (E.step_off hx.1 m e).1
    exact Set.disjoint_left.mp cut.disjoint
      (show (x,y) ∈ E.arrows from E.arrow_iff.mpr ⟨e,hx.1.1,t,l⟩) (F.arrow_iff.mpr ⟨e,hx.1.1,t,h⟩)
  by_contra m
  obtain ⟨y,t,e,h⟩ := E.step hx.1
  have l := (F.step_off hx.2 m e).1
  exact Set.disjoint_left.mp cut.disjoint
    (show (x,y) ∈ E.arrows from E.arrow_iff.mpr ⟨e,hx.1.1,t,h⟩) (F.arrow_iff.mpr ⟨e,hx.1.1,t,l⟩)

lemma Divides.smaller :
    E.arrows.ncard < C.arrows.ncard ∧ F.arrows.ncard < C.arrows.ncard := by
  have e := (Set.ncard_pos (s := E.arrows)).mpr E.arrows_nonempty
  have f := (Set.ncard_pos (s := F.arrows)).mpr F.arrows_nonempty
  rw [cut.cover,Set.ncard_union_eq cut.disjoint]
  omega

#print axioms access
#print axioms step_off
#print axioms step
#print axioms vertices
#print axioms forward_arrow
#print axioms arrows
#print axioms arrows_nonempty
#print axioms Divides
#print axioms Divides.cover
#print axioms Divides.disjoint
#print axioms Divides.union
#print axioms Divides.meet
#print axioms Divides.smaller

end Sheet
end GNRS.Round
