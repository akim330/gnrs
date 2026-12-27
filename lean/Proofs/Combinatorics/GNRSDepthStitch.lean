import Proofs.Combinatorics.GNRSDepthSurface

/-!
# Attaching a polygonal layer to an existing surface

Specify the common open paths by their endpoints and directed
side count. The remaining perimeters are the symmetric difference
of exposed sides. Chords shared in the interiors are harmless.
Only their extra copies are subdivided.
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

variable {R R' : Set (List V)}


/-- The open darts common to a listed surface and an incoming layer. -/
def sharedSides (R : Set (List V)) (Q : K → V → V → Prop) :=
  {p : V × V | Rim R p.1 p.2 ∧ Exposed Q p.1 p.2}

/-- A seam specification on the original labels. The resulting
hole description can be given in either traversal direction. -/
structure Stitch (S T : Set V) (R R' : Set (List V)) (Q : K → V → V → Prop) : Prop where
  common : (S ∩ T).Nonempty
  meet : ∀ ⦃x⦄, x ∈ S → x ∈ T → ∃ y, Rim R x y ∧ Exposed Q x y
  update : ∀ x y, Rim R' x y ↔
    (Rim R x y ∧ ¬Exposed Q x y) ∨ (Exposed Q x y ∧ ¬Rim R x y)

namespace Surface
variable (A : Surface S R d) (M : Mesh T Q e) (h : Stitch S T R R' Q)

include h in
theorem seam : Seam A.base (A.label '' T) A.sides (Promote A.label Q) := by
  refine ⟨by rw [A.shared]; exact h.common.image _,?_⟩
  intro a u v
  obtain ⟨x,⟨g,l⟩,rfl⟩ := (A.shared T).subset ⟨u,v⟩
  obtain ⟨y,rim,ex⟩ := h.meet g l
  exact ⟨A.label y,A.open_iff.mpr rim,(Promote.at_border A.injective).mpr ex⟩

include M h

/-- Preserve all old and all incoming graph edges as genuine edges
among the original labels. The witnesses need not be minors. -/
theorem attach
    (count : 2*n + 4 + (sharedSides R Q).ncard = 2*d + 2*e + 2*(S ∩ T).ncard) :
    ∃ B : Surface (S ∪ T) R' n, ∀ x y, B.Edge x y ↔ A.Edge x y ∨ Side Q x y := by
  have _ := A.finite
  have N := Promote.mesh A.injective M
  obtain ⟨U,U',P',Q',r⟩ := Resolved.resolve A.mesh N
  have join := A.seam h
  have lifted : Mesh (U ∪ U') (glue P' Q') n := by
    apply r.attach join
    rw [A.together,A.shared,Set.ncard_image_of_injective _ (A.injective.prodMap A.injective),
      Set.ncard_image_of_injective _ A.injective]
    exact count
  let f : V → Reserve A.W := fun x => original (A.label x)
  have members (x : V) : f x ∈ U ∪ U' ↔ x ∈ S ∪ T := by
    rw [Set.mem_union,r.left.members,r.right.members,A.exact]
    exact or_congr Iff.rfl ⟨fun ⟨_,m,e⟩ => A.injective e ▸ m,fun m => ⟨x,m,rfl⟩⟩
  have boundary (a b : Reserve A.W) :
      Exposed (glue P' Q') a b ↔ ∃ x y, f x = a ∧ f y = b ∧ Rim R' x y := by
    rw [r.open_eq join]
    constructor
    · rintro ⟨u,v,rfl,rfl,k⟩
      have old : ∃ x y, A.label x = u ∧ A.label y = v := by
        rcases k with ⟨e,_⟩|⟨e,_⟩
        · obtain ⟨x,y,a,b,_⟩ := (A.border u v).mp e
          exact ⟨x,y,a,b⟩
        obtain ⟨x,y,_,a,b⟩ := (Promote.border A.injective).mp e
        exact ⟨x,y,a,b⟩
      obtain ⟨x,y,rfl,rfl⟩ := old
      refine ⟨x,y,rfl,rfl,(h.update x y).mpr ?_⟩
      rwa [A.open_iff,Promote.at_border A.injective] at k
    rintro ⟨x,y,rfl,rfl,e⟩
    refine ⟨A.label x,A.label y,rfl,rfl,?_⟩
    rw [A.open_iff,Promote.at_border A.injective]
    exact (h.update x y).mp e
  refine ⟨⟨_,inferInstance,_,f,original_inj.comp A.injective,_,_,lifted,members,boundary⟩,?_⟩
  intro x y
  exact (r.kept A.mesh N).trans (or_congr Iff.rfl (Promote.at_side A.injective))

/-- Attaching a disk on r disjoint nontrivial paths adds r minus
one to the sum of genus and number of holes. -/
theorem band {r : ℕ} (disk : e = 1)
    (paths : (sharedSides R Q).ncard + 2*r = 2*(S ∩ T).ncard)
    (eq : n+1 = d+r) :
    ∃ B : Surface (S ∪ T) R' n, ∀ x y, B.Edge x y ↔ A.Edge x y ∨ Side Q x y :=
  A.attach M h (by omega)

#print axioms sharedSides
#print axioms Stitch
#print axioms seam
#print axioms attach
#print axioms band

end Surface
end GNRS.Depth
