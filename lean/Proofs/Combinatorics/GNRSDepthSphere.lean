import Proofs.Combinatorics.GNRSDepthCircle

/-!
# The fan gives exactly the darts of the capped graph

The old polygons supply all base darts except the reverse rim
darts. The fan supplies those missing darts and both directions
of each spoke. No other ambient vertex label is used.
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


theorem old_next {u v : V ⊕ Fin 1} : Next (L.map old) u v ↔
    ∃ x y, Next L x y ∧ old x = u ∧ old y = v := by
  refine ⟨Next.of_map,?_⟩
  rintro ⟨x,y,h,rfl,rfl⟩
  exact h.map _

include P

theorem ordinary (x y : V) :
    Uses (capped L F) (old x) (old y) ↔ Uses F x y ∨ Next L y x := by
  rw [capped,uses_union,map_uses,Fan.uses (opening P).long,old_next]
  simp [old,pole]

theorem depart (x : V) (i : Fin 1) :
    Uses (capped L F) (old x) (.inr i) ↔ x ∈ L := by
  have e : i = 0 := Subsingleton.elim _ _
  subst i
  rw [capped,uses_union,map_uses,Fan.uses (opening P).long,old_next]
  simp [old,pole]

theorem arrive (x : V) (i : Fin 1) :
    Uses (capped L F) (.inr i) (old x) ↔ x ∈ L := by
  have e : i = 0 := Subsingleton.elim _ _
  subst i
  rw [capped,uses_union,map_uses,Fan.uses (opening P).long,old_next]
  simp [old,pole]

theorem distinct (i j : Fin 1) : ¬ Uses (capped L F) (.inr i) (.inr j) := by
  rw [capped,uses_union,map_uses,Fan.uses (opening P).long,old_next]
  simp [old,pole]

theorem active {u v : V ⊕ Fin 1} (e : Uses (capped L F) u v) :
    ∃ w : S ⊕ Fin 1, label w = u := by
  rcases u with x | i
  · have hx : x ∈ S := by
      rcases v with y | j
      · rcases (ordinary P x y).mp e with h | h
        · exact ((P.uses x y).mp h).1
        exact P.inside h.right
      exact P.inside ((depart P x j).mp e)
    exact ⟨.inl ⟨x,hx⟩,rfl⟩
  exact ⟨.inr i,rfl⟩

theorem ground (x y : S) :
    Uses (capped L F) (old x) (old y) ↔ (perimeter G L).Adj x y := by
  rw [ordinary P,P.uses]
  constructor
  · rintro (⟨_,_,e|e,_⟩ | e)
    · exact ⟨e.ne,.inl e⟩
    · exact ⟨e.ne P.nd,.inr (.inl e)⟩
    exact ⟨(e.ne P.nd).symm,.inr (.inr e)⟩
  rintro ⟨_,h⟩
  by_cases rev : Next L y x
  · exact .inr rev
  exact .inl ⟨x.property,y.property,h.imp_right (fun m => m.resolve_right rev),rev⟩

theorem uses (u v : S ⊕ Fin 1) :
    Uses (capped L F) (label u) (label v) ↔ (graph G S L).Adj u v := by
  rcases u with x | i <;> rcases v with y | j
  · exact ground P x y
  · exact (depart P x j).trans ⟨fun h => ⟨h,Subsingleton.elim _ _⟩,fun ⟨h,_⟩ => h⟩
  · exact (arrive P y i).trans ⟨fun h => ⟨h,Subsingleton.elim _ _⟩,fun ⟨h,_⟩ => h⟩
  exact ⟨distinct P i j,False.elim⟩

theorem closed [Finite V] : Closed (graph G S L) label (capped L F) :=
  ⟨faces P,inj,fun _ _ => active P,uses P⟩

#print axioms old_next
#print axioms ordinary
#print axioms depart
#print axioms arrive
#print axioms distinct
#print axioms active
#print axioms ground
#print axioms uses
#print axioms closed

end Circle
end GNRS.Depth
