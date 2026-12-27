import Proofs.Combinatorics.GNRSDepthPolygons

/-!
# A disk is a layer of Euler parameter one

The missing orientations are exactly the reverse perimeter darts.
Interior access and the cyclic perimeter supply connectivity.
Thus any disk produced by the two-path theorem can be used as the
initial layer or as an incoming piece of a larger surface.
-/

noncomputable section
open scoped Classical
namespace GNRS.Depth
open SimpleGraph Vortex

universe u
variable {V : Type u}

open Relation Disc
variable {J K W : Type u} {P : J → V → V → Prop} {Q : K → V → V → Prop}
  {S T : Set V} {d e n : ℕ} {x y z t u v : V} {i j k : J}

namespace Polygons
variable {F : Set (List V)} {G : SimpleGraph V} {L : List V} (D : Disc.Patch G S L F)


include D

theorem complete :
    arrows (polygons F) = darts F ∪ {p : V × V | Next L p.2 p.1} := by
  ext ⟨x,y⟩
  change Side (polygons F) x y ↔ Uses F x y ∨ Next L y x
  rw [incidence]
  constructor
  · rintro (h|h)
    · exact .inl h
    obtain ⟨hy,hx,k,_⟩ := (D.uses _ _).mp h
    by_cases rev : Next L y x
    · exact .inr rev
    exact .inl ((D.uses _ _).mpr ⟨hx,hy,.inl (k.resolve_right rev).symm,rev⟩)
  exact fun m => m.imp_right (fun h =>
    (D.uses _ _).mpr ⟨D.inside h.left,D.inside h.right,.inr h,h.asymm D.nd D.long⟩)

theorem euler [Finite V] :
    2*S.ncard + 2*Nat.card F + 2*1 = (arrows (polygons F)).ncard + 4 := by
  have sep : Disjoint (darts F) {p : V × V | Next L p.2 p.1} := by
    rw [Set.disjoint_left]
    rintro ⟨x,y⟩ h e
    exact ((D.uses x y).mp h).2.2.2 e
  rw [complete D,Set.ncard_union_eq sep,Fan.backwards D.nd D.long,Nat.card_coe_set_eq]
  have := D.euler
  omega

theorem reach (hx : x ∈ S) : ∃ y ∈ L, EqvGen (Side (polygons F)) x y := by
  obtain ⟨t,ht,A,sub,conn,hx,hy⟩ := D.access x hx
  refine ⟨t,ht,Disc.propagate conn hx (.refl x) ?_ hy⟩
  intro u hu v hv g path
  exact .trans _ _ _ path (.rel _ _ (actual D (sub hu) (sub hv) g))

theorem connected (hx : x ∈ S) (hy : y ∈ S) : EqvGen (Side (polygons F)) x y := by
  obtain ⟨a,ha,p⟩ := reach D hx
  obtain ⟨b,hb,q⟩ := reach D hy
  have ab := list_chain (R := Side (polygons F))
    (fun _ _ h => .rel _ _ (exposed D h).side) ha hb
  exact .trans _ _ _ p (.trans _ _ _ ab (.symm _ _ q))

theorem mesh [Finite V] : Mesh S (polygons F) 1 := by
  refine ⟨D.finite,fun _ _ _ => Border.symm,fun i _ _ e => (touches D ⟨i,e⟩).1,
    fun i _ _ e => Border.ne e (D.simple _ i.property),?_,?_,?_,
    fun _ _ _ _ _ => pair D.toFaces,?_,?_,fun _ _ => connected D,euler D⟩
  · intro i
    have long := D.size _ i.property
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil i.val (by intro e; simp [e] at long)
    obtain ⟨y,h⟩ := Next.out (by omega) hx
    exact ⟨x,y,.inl h⟩
  · intro i a b h
    exact Border.turn (D.simple _ i.property) (D.size _ i.property) h
  · intro i a b c f h k
    exact Border.chain (Border.left h) (Border.left k)
  · intro a b c h k
    refine EqvGen.mono ?_ _ _ (D.vertex (incidence.mp h) (incidence.mp k))
    rintro _ _ ⟨i,m,g,l⟩
    exact ⟨⟨i,m⟩,.inr g,.inl l⟩
  have long := D.long
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil L (by intro e; simp [e] at long)
  exact ⟨x,D.inside hx⟩

/-- Start a surface with one hole and genus zero. -/
def initial [Finite V] : Surface S {L} 1 where
  W := V
  finite := inferInstance
  I := F
  label := id
  injective := Function.injective_id
  base := S
  sides := polygons F
  mesh := mesh D
  exact _ := Iff.rfl
  border x y := by
    simp only [border D,rim_one,id]
    exact ⟨fun m => ⟨x,y,rfl,rfl,m⟩,by rintro ⟨_,_,rfl,rfl,m⟩; exact m⟩

#print axioms complete
#print axioms euler
#print axioms reach
#print axioms connected
#print axioms mesh
#print axioms initial

end Polygons
end GNRS.Depth
