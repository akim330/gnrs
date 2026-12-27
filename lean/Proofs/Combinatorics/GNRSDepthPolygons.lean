import Proofs.Combinatorics.GNRSDepthStitch

/-!
# Incidences of a disk as an unoriented mesh

Each directed side of the oriented patch belongs to only one
face. A nonboundary edge has two incident faces, one in each
direction. A boundary side is exposed. Forgetting orientations
preserves all these incidences and the original links.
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


/-- Give each listed polygon its own label and forget its orientation. -/
def polygons (F : Set (List V)) (i : F) := Border i.val

namespace Polygons
variable {F : Set (List V)} {G : SimpleGraph V} {L : List V} (D : Disc.Patch G S L F)

theorem incidence : Side (polygons F) x y ↔ Inc F x y := by
  constructor
  · rintro ⟨i,h|h⟩
    · exact .inl ⟨_,i.property,h⟩
    exact .inr ⟨_,i.property,h⟩
  rintro (⟨i,m,h⟩|⟨i,m,h⟩)
  · exact ⟨⟨i,m⟩,.inl h⟩
  exact ⟨⟨i,m⟩,.inr h⟩

theorem incident (H : Faces F) {i : F} (a : Next i.val x y) {j : F}
    (b : polygons F j x y) (ne : j ≠ i) : Next j.val y x :=
  b.resolve_left (fun e => ne (Subtype.ext (H.unique j.property i.property e a)))

theorem pair (H : Faces F) {i j k : F} (a : polygons F i x y)
    (b : polygons F j x y) (c : polygons F k x y) (ji : j ≠ i) (ki : k ≠ i) :
    j = k := by
  rcases a with h|h
  · exact Subtype.ext (H.unique j.property k.property
      (incident H h b ji) (incident H h c ki))
  exact Subtype.ext (H.unique j.property k.property
    (incident H h (Or.symm b) ji) (incident H h (Or.symm c) ki))

theorem symmetric (e : Exposed (polygons F) x y) : Exposed (polygons F) y x := by
  obtain ⟨i,h,one⟩ := e
  exact ⟨i,Or.symm h,fun j g => one j (Or.symm g)⟩

include D

theorem touches (e : Side (polygons F) x y) : x ∈ S ∧ y ∈ S := by
  rcases incidence.mp e with h|h
  · exact ⟨((D.uses _ _).mp h).1,((D.uses _ _).mp h).2.1⟩
  exact ⟨((D.uses _ _).mp h).2.1,((D.uses _ _).mp h).1⟩

theorem actual (hx : x ∈ S) (hy : y ∈ S) (e : G.Adj x y) : Side (polygons F) x y := by
  apply incidence.mpr
  by_cases rev : Next L y x
  · exact .inr ((D.uses _ _).mpr ⟨hy,hx,.inr rev,rev.asymm D.nd D.long⟩)
  exact .inl ((D.uses _ _).mpr ⟨hx,hy,.inl e,rev⟩)

theorem exposed (h : Next L x y) : Exposed (polygons F) x y := by
  have f := (D.uses x y).mpr ⟨D.inside h.left,D.inside h.right,.inr h,h.asymm D.nd D.long⟩
  obtain ⟨i,hi,k⟩ := f
  refine ⟨⟨i,hi⟩,.inl k,?_⟩
  intro j g
  by_contra ne
  have rev := incident D.toFaces (i := ⟨i,hi⟩) k g ne
  exact ((D.uses y x).mp ⟨_,j.property,rev⟩).2.2.2 h

theorem interior (e : Exposed (polygons F) x y) {i : F} (h : Next i.val x y) :
    Next L x y := by
  obtain ⟨hx,hy,k,_⟩ := (D.uses _ _).mp ⟨_,i.property,h⟩
  by_contra off
  obtain ⟨j,hj,rev⟩ := (D.uses y x).mpr ⟨hy,hx,.inl (k.resolve_right off).symm,off⟩
  have eq : (⟨j,hj⟩ : F) = i := e.unique (.inr rev) (.inl h)
  have same : j = i.val := congrArg Subtype.val eq
  subst j
  exact h.asymm (D.simple _ i.property) (D.size _ i.property) rev

theorem border : Exposed (polygons F) x y ↔ Border L x y := by
  constructor
  · intro e
    obtain ⟨i,h|h⟩ := e.side
    · exact .inl (interior D e (i := i) h)
    exact .inr (interior D (symmetric e) (i := i) h)
  exact fun h => h.elim (exposed D) (fun e => symmetric (exposed D e))

#print axioms polygons
#print axioms incidence
#print axioms incident
#print axioms pair
#print axioms symmetric
#print axioms touches
#print axioms actual
#print axioms exposed
#print axioms interior
#print axioms border

end Polygons
end GNRS.Depth
