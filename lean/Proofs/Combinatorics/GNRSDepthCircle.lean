import Proofs.Combinatorics.GNRSDepthSeal

/-!
# A disk with a fresh pole

Complete the graph by its cyclic boundary edges and take the
auxiliary graph with one pole. Keep the ambient labels for the
old faces. Only the new fan has a vertex with the right label.
-/

noncomputable section
open scoped Classical
namespace GNRS.Depth
open SimpleGraph Vortex

universe u
variable {V : Type u}

open Disc
namespace Circle
variable {G : SimpleGraph V} {S : Set V} {L : List V} {F : Set (List V)}
  {x y : V} (P : Disc.Patch G S L F)


/-- Keep all old edges, and add both directions of each rim side. -/
def perimeter (G : SimpleGraph V) (L : List V) : SimpleGraph V where
  Adj x y := x ≠ y ∧ (G.Adj x y ∨ Border L x y)
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.imp Adj.symm Border.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem contains : G ≤ perimeter G L := fun _ _ e => ⟨e.ne,.inl e⟩

def owner (_ : nodes L) : Fin 1 := 0

def graph (G : SimpleGraph V) (S : Set V) (L : List V) :=
  auxiliary (perimeter G L) S (nodes L) owner

def old (x : V) : V ⊕ Fin 1 := .inl x
def pole : V ⊕ Fin 1 := .inr 0

def label : S ⊕ Fin 1 → V ⊕ Fin 1
  | .inl x => old x.val
  | .inr i => .inr i

theorem inj : Function.Injective (@label V S) := by
  rintro (x|i) (y|j) e
  · exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj e))
  · cases e
  · cases e
  exact congrArg Sum.inr (Subsingleton.elim _ _)

theorem old_inj : Function.Injective (@old V) := fun _ _ e => Sum.inl.inj e

/-- Oriented polygons, including all the fan triangles. -/
def capped (L : List V) (F : Set (List V)) :=
  List.map old '' F ∪ fan pole (L.map old)

include P

theorem opening : Opening (List.map old '' F) (L.map old) pole := by
  refine ⟨P.nd.map old_inj,by simpa using P.long,?_,?_⟩
  · intro a h
    obtain ⟨x,y,_,bad,_⟩ := map_inc.mp h
    cases bad
  intro a b h
  obtain ⟨x,y,e,rfl,rfl⟩ := h.of_map
  refine ⟨map_uses.mpr ⟨x,y,(P.uses _ _).mpr ⟨P.inside e.left,P.inside e.right,
    .inr e,e.asymm P.nd P.long⟩,rfl,rfl⟩,?_⟩
  intro m
  obtain ⟨u,v,k,hu,hv⟩ := map_uses.mp m
  have uy := old_inj hu
  have vx := old_inj hv
  subst u v
  exact ((P.uses _ _).mp k).2.2.2 e

variable [Finite V]

theorem faces : Faces (capped L F) :=
  (opening P).faces (rename_faces P.toFaces old_inj)

theorem count : (capped L F).ncard = F.ncard + L.length := by
  rw [capped,(opening P).count (rename_faces P.toFaces old_inj),
    rename_count _ old_inj,List.length_map]

theorem dart_count : (darts (capped L F)).ncard = (darts F).ncard + 3 * L.length := by
  rw [capped,(opening P).dart_count,rename_darts _ old_inj,List.length_map]

#print axioms perimeter
#print axioms contains
#print axioms owner
#print axioms graph
#print axioms old
#print axioms pole
#print axioms label
#print axioms inj
#print axioms old_inj
#print axioms capped
#print axioms opening
#print axioms faces
#print axioms count
#print axioms dart_count

end Circle
end GNRS.Depth
