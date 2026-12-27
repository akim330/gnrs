import Proofs.Combinatorics.GNRSDepthMesh

/-!
# Incidences of a gluing of polygonal meshes

A seam consists of common edges that are exposed on each side.
At every common vertex there must be a common edge. These precise
conditions prevent a third face on an edge and keep all vertex
links connected. They allow several seams at once.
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


/-- Faces from the two meshes retain their old boundaries. -/
def glue (P : J → V → V → Prop) (Q : K → V → V → Prop) :
    J ⊕ K → V → V → Prop := Sum.elim P Q

/-- An incident side on each piece must be exposed in both pieces.
The common sides need not be connected to each other. -/
structure Joint (S T : Set V) (P : J → V → V → Prop) (Q : K → V → V → Prop) : Prop where
  common : (S ∩ T).Nonempty
  meet : ∀ ⦃x⦄, x ∈ S → x ∈ T → ∃ y, Side P x y ∧ Side Q x y
  exposed : ∀ ⦃x y⦄, Side P x y → Side Q x y → Exposed P x y ∧ Exposed Q x y

namespace Joint
variable (h : Joint S T P Q)

theorem side : Side (glue P Q) x y ↔ Side P x y ∨ Side Q x y := by
  constructor
  · rintro ⟨i|j,m⟩
    · exact .inl ⟨i,m⟩
    exact .inr ⟨j,m⟩
  rintro (⟨i,m⟩ | ⟨j,m⟩)
  · exact ⟨.inl i,m⟩
  exact ⟨.inr j,m⟩

theorem edges : arrows (glue P Q) = arrows P ∪ arrows Q := by
  ext
  exact side

/-- A seam side disappears from the boundary. An exposed side
on only one mesh remains on the boundary after gluing. -/
theorem border : Exposed (glue P Q) x y ↔
    (Exposed P x y ∧ ¬Side Q x y) ∨ (Exposed Q x y ∧ ¬Side P x y) := by
  constructor
  · rintro ⟨i|j,h,one⟩
    · exact .inl ⟨⟨i,h,fun k hk => Sum.inl.inj (one (.inl k) hk)⟩,
        fun ⟨k,hk⟩ => by cases one (.inr k) hk⟩
    exact .inr ⟨⟨j,h,fun k hk => Sum.inr.inj (one (.inr k) hk)⟩,
      fun ⟨k,hk⟩ => by cases one (.inl k) hk⟩
  rintro (⟨⟨i,m,one⟩,off⟩ | ⟨⟨j,m,one⟩,off⟩)
  · refine ⟨.inl i,m,?_⟩
    rintro (k|k) g
    · exact congrArg Sum.inl (one k g)
    exact (off ⟨k,g⟩).elim
  refine ⟨.inr j,m,?_⟩
  rintro (k|k) g
  · exact (off ⟨k,g⟩).elim
  exact congrArg Sum.inr (one k g)

include h

theorem pair (M : Mesh S P d) (N : Mesh T Q e) {i j k : J ⊕ K}
    (hi : glue P Q i x y) (hj : glue P Q j x y) (hk : glue P Q k x y)
    (ji : j ≠ i) (ki : k ≠ i) : j = k := by
  cases i <;> cases j <;> cases k
  · exact congrArg Sum.inl (M.pair hi hj hk (fun m => ji (congrArg _ m)) (fun m => ki (congrArg _ m)))
  · exact (ji (congrArg Sum.inl ((h.exposed ⟨_,hi⟩ ⟨_,hk⟩).1.unique hj hi))).elim
  · exact (ki (congrArg Sum.inl ((h.exposed ⟨_,hi⟩ ⟨_,hj⟩).1.unique hk hi))).elim
  · exact congrArg Sum.inr ((h.exposed ⟨_,hi⟩ ⟨_,hj⟩).2.unique hj hk)
  · exact congrArg Sum.inl ((h.exposed ⟨_,hj⟩ ⟨_,hi⟩).1.unique hj hk)
  · exact (ki (congrArg Sum.inr ((h.exposed ⟨_,hj⟩ ⟨_,hi⟩).2.unique hk hi))).elim
  · exact (ji (congrArg Sum.inr ((h.exposed ⟨_,hk⟩ ⟨_,hi⟩).2.unique hj hi))).elim
  exact congrArg Sum.inr (N.pair hi hj hk (fun m => ji (congrArg _ m)) (fun m => ki (congrArg _ m)))

#print axioms glue
#print axioms Joint
#print axioms side
#print axioms edges
#print axioms border
#print axioms pair

end Joint
end GNRS.Depth
