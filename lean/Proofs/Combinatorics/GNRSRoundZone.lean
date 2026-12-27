import Proofs.Combinatorics.GNRSRoundDirection

/-!
# Recovering a region between two circuits from directed counts

The inner disk accounts for one direction of each edge on the
inner boundary. The reverse direction belongs to a sector. Thus
all boundary vertices survive in the annulus, including those
with no radial edge.
-/

noncomputable section
open scoped Classical
namespace GNRS.Round
open SimpleGraph Disc Column Set

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {D : Rotation G}
  {x y z a b c d u v : V} {L M N O P Q W : List V} {A B S T : Set V}

namespace Sheet
variable (C : Sheet D S L) (H : Sheet D S O) (E : Sheet D S M) (F : Sheet D S N)

/-- For a disk contained in another, touching the old rim
requires touching the new rim. -/
lemma edge_contact (sub : E.arrows ⊆ C.arrows) (hx : x ∈ E.face) (b : x ∈ L) :
    x ∈ M := by
  by_contra m
  obtain ⟨a,_,p,_⟩ := C.circuit.adjacent b
  have u := (E.step_off hx m (C.circuit.edge p).symm).1
  have t := sub (show (x,a) ∈ E.arrows from E.arrow_iff.mpr
    ⟨(C.circuit.edge p).symm,hx.1,C.inside p.left,u⟩)
  have k : C.count x a = 2 := (C.arrow_iff.mp t).2.2.2
  have := C.backward p
  omega

lemma disjoint_contact (sep : Disjoint E.arrows F.arrows) (e : x ∈ E.face)
    (f : x ∈ F.face) : x ∈ M := by
  by_contra r
  obtain ⟨y,m,h,g⟩ := F.step f
  exact Set.disjoint_left.mp sep (show (x,y) ∈ E.arrows from E.arrow_iff.mpr
    ⟨h,e.1,m,(E.step_off e r h).1⟩) (F.arrow_iff.mpr ⟨h,e.1,m,g⟩)

lemma arrows_sub (sub : E.arrows ⊆ C.arrows) : E.face ⊆ C.face := by
  intro x m
  obtain ⟨y,h⟩ := E.vertices.mp m
  exact C.vertices.mpr ⟨y,sub (show (x,y) ∈ E.arrows from h)⟩

/-- The vertices of the intervening annulus, including both rims. -/
def zone := C.face \ (H.face \ nodes O)

/-- E,F split the annulus between C and H. -/
def Split : Prop :=
  ∀ ⦃x y⦄, x ∈ S → y ∈ S → G.Adj x y →
    C.count x y = E.count x y + F.count x y + H.count x y

namespace Split
variable {C H E F} (s : C.Split H E F)
include s

lemma swap : C.Split H F E := by
  intro x y m n e
  rw [s m n e,add_comm (E.count _ _) (F.count _ _)]

lemma sub : E.arrows ⊆ C.arrows := by
  rintro ⟨x,y⟩ p
  obtain ⟨e,u,v,h⟩ := E.arrow_iff.mp p
  refine C.arrow_iff.mpr ⟨e,u,v,?_⟩
  have := s u v e
  have := C.dichotomy u e
  have := F.dichotomy u e
  have := H.dichotomy u e
  omega

lemma apart : Disjoint E.arrows F.arrows := by
  refine Set.disjoint_left.mpr ?_
  rintro ⟨x,y⟩ p q
  obtain ⟨e,u,v,h⟩ := E.arrow_iff.mp p
  have := (F.arrow_iff.mp q).2.2.2
  have := s u v e
  have := C.dichotomy u e
  have := H.dichotomy u e
  omega

lemma clear : Disjoint E.arrows H.arrows := by
  refine Set.disjoint_left.mpr ?_
  rintro ⟨x,y⟩ p q
  obtain ⟨e,u,v,h⟩ := E.arrow_iff.mp p
  have := (H.arrow_iff.mp q).2.2.2
  have := s u v e
  have := C.dichotomy u e
  have := F.dichotomy u e
  omega

lemma difference : C.arrows \ H.arrows = E.arrows ∪ F.arrows := by
  refine Set.Subset.antisymm ?_ (Set.union_subset
    (fun _ p => ⟨s.sub p,Set.disjoint_left.mp s.clear p⟩)
    (fun _ p => ⟨s.swap.sub p,Set.disjoint_left.mp s.swap.clear p⟩))
  rintro ⟨x,y⟩ ⟨m,n⟩
  obtain ⟨e,u,v,h⟩ := C.arrow_iff.mp m
  change C.count x y = 2 at h
  have k : H.count x y ≠ 2 := fun g => n (H.arrow_iff.mpr ⟨e,u,v,g⟩)
  have eq : C.count x y = E.count x y + F.count x y + H.count x y := s u v e
  have := E.dichotomy (x := x) (y := y) u e
  have := F.dichotomy (x := x) (y := y) u e
  have := H.dichotomy (x := x) (y := y) u e
  by_cases r : E.count x y = 2
  · exact .inl (E.arrow_iff.mpr ⟨e,u,v,r⟩)
  exact .inr (F.arrow_iff.mpr ⟨e,u,v,by change F.count x y = 2; omega⟩)

lemma meet : E.face ∩ F.face = nodes M ∩ nodes N :=
  Set.Subset.antisymm (fun _ h =>
    ⟨E.disjoint_contact F s.apart h.1 h.2,F.disjoint_contact E s.apart.symm h.2 h.1⟩)
    (fun _ h => ⟨E.rim h.1,F.rim h.2⟩)

lemma outer : E.face ∩ nodes L = nodes M ∩ nodes L :=
  Set.Subset.antisymm (fun _ h => ⟨C.edge_contact E s.sub h.1 h.2,h.2⟩)
    (fun _ h => ⟨E.rim h.1,h.2⟩)

lemma inner : E.face ∩ H.face = nodes M ∩ nodes O :=
  Set.Subset.antisymm (fun _ h =>
    ⟨E.disjoint_contact H s.clear h.1 h.2,H.disjoint_contact E s.clear.symm h.2 h.1⟩)
    (fun _ h => ⟨E.rim h.1,H.rim h.2⟩)

lemma stays : E.face ⊆ C.zone H :=
  fun _ h => ⟨C.arrows_sub E s.sub h,fun g =>
    g.2 (H.disjoint_contact E s.clear.symm g.1 h)⟩

lemma union (sep : Disjoint (nodes L) (nodes O)) : E.face ∪ F.face = C.zone H := by
  refine Set.Subset.antisymm (Set.union_subset s.stays s.swap.stays) ?_
  intro x m
  have active : ∃ y, (x,y) ∈ C.arrows \ H.arrows := by
    by_cases u : x ∈ H.face
    · have t : x ∈ O := by_contra fun no => m.2 ⟨u,no⟩
      obtain ⟨a,_,p,_⟩ := H.circuit.adjacent t
      have e := (H.circuit.edge p).symm
      have off : x ∉ L := fun n => Set.disjoint_left.mp sep n t
      refine ⟨a,C.arrow_iff.mpr ⟨e,m.1.1,H.inside p.left,(C.step_off m.1 off e).1⟩,?_⟩
      intro q
      have := H.backward p
      have hc : H.count x a = 2 := (H.arrow_iff.mp q).2.2.2
      omega
    obtain ⟨y,p⟩ := C.vertices.mp m.1
    exact ⟨y,p,fun q => u (H.vertices.mpr ⟨y,q⟩)⟩
  rw [s.difference] at active
  obtain ⟨y,p|p⟩ := active
  · exact .inl (E.vertices.mpr ⟨y,p⟩)
  exact .inr (F.vertices.mpr ⟨y,p⟩)

#print axioms swap
#print axioms sub
#print axioms apart
#print axioms clear
#print axioms difference
#print axioms meet
#print axioms outer
#print axioms inner
#print axioms stays
#print axioms union

end Split
#print axioms edge_contact
#print axioms disjoint_contact
#print axioms arrows_sub
#print axioms zone
#print axioms Split
end Sheet
end GNRS.Round
