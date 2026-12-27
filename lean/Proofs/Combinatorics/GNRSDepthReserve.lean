import Proofs.Combinatorics.GNRSDepthPromote

/-!
# A private supply of subdivision vertices

The ambient extension has the same universe as the graph. Its new
vertices are named by the ordered edges that caused a conflict.
Once one direction has been subdivided, the opposite request has
no work left to do. All old open sides preserve their exact labels.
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

variable {A : Set (V × V)}


/-- Old names and the available private midpoints. -/
abbrev Reserve (V : Type u) := V ⊕ (V × V)

def original (x : V) : Reserve V := .inl x

theorem original_inj : Function.Injective (@original V) := fun _ _ h => Sum.inl.inj h

/-- Edges selected in either direction for subdivision. -/
def Selected (A : Set (V × V)) (x y : V) := (x,y) ∈ A ∨ (y,x) ∈ A

theorem selected_insert :
    Selected (insert (x,y) A) u v ↔ Ends (original x) (original y) (original u) (original v) ∨
      Selected A u v := by
  simp only [Selected,Set.mem_insert_iff,Prod.mk.injEq,Ends,original,Sum.inl.injEq]
  grind

/-- The exact effects of a partial sequence of subdivisions. -/
structure Reserved (S : Set V) (P : J → V → V → Prop) (d : ℕ) (A : Set (V × V))
    (U : Set (Reserve V)) (B : J → Reserve V → Reserve V → Prop) : Prop where
  mesh : Mesh U B d
  members : ∀ x, original x ∈ U ↔ x ∈ S
  names : ∀ p, Sum.inr p ∈ U → p ∈ A
  sides : ∀ x y, Side B (original x) (original y) ↔ Side P x y ∧ ¬Selected A x y
  border : ∀ a b, Exposed B a b ↔ ∃ x y, Exposed P x y ∧ original x = a ∧ original y = b

namespace Reserved

theorem start (M : Mesh S P d) :
    Reserved S P d ∅ (original '' S) (Promote original P) := by
  refine ⟨Promote.mesh original_inj M,?_,?_,?_,fun _ _ => Promote.border original_inj⟩
  · exact fun x => ⟨fun ⟨_,m,e⟩ => original_inj e ▸ m,fun h => ⟨x,h,rfl⟩⟩
  · rintro p ⟨x,_,e⟩
    cases e
  intro x y
  simp [Promote.at_side original_inj,Selected]

variable {U : Set (Reserve V)} {B : J → Reserve V → Reserve V → Prop}
  (R : Reserved S P d A U B)
include R

theorem original_border (x y : V) : Exposed B (original x) (original y) ↔ Exposed P x y := by
  rw [R.border]
  exact ⟨fun ⟨u,v,h,e,k⟩ => original_inj e ▸ original_inj k ▸ h,
    fun h => ⟨x,y,h,rfl,rfl⟩⟩

theorem skip (gone : ¬Side B (original x) (original y)) : Reserved S P d (insert (x,y) A) U B := by
  refine ⟨R.mesh,R.members,fun p m => .inr (R.names p m),?_,R.border⟩
  intro u v
  rw [selected_insert]
  by_cases e : Ends (original x) (original y) (original u) (original v)
  · have neg : ¬Side B (original u) (original v) := by
      rcases e with ⟨g,h⟩ | ⟨g,h⟩
      · rwa [← g,← h]
      rw [← g,← h]
      exact fun h => gone (R.mesh.reverse h)
    simp [neg,e]
  simp [R.sides,e]

#print axioms original
#print axioms original_inj
#print axioms Selected
#print axioms selected_insert
#print axioms Reserved
#print axioms start
#print axioms original_border
#print axioms skip

end Reserved
end GNRS.Depth
