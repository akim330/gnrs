import Proofs.Combinatorics.GNRSDepthBoundary

/-!
# Closed polygon listings with arbitrary vertex labels

The vertices of the graph need only inject into the type of
the listed labels. The active labels are precisely the ones needed
for the side and corner checks. Every face can be listed in either
direction without affecting these hypotheses. In particular an
edge may have equal directions in its two lists.
-/

noncomputable section
open scoped Classical
namespace GNRS.Depth
open SimpleGraph Vortex

universe u
variable {V : Type u}

variable {J A B : Type*} {G : SimpleGraph V}
open Relation

open Disc
variable {L : List A} {x y z : A}


/-- Input for nonorientable as well as orientable surfaces. An
index i names a face independently of the listing it carries. -/
structure Listing (G : SimpleGraph V) (η : V → A) (L : J → List A) : Prop where
  inj : Function.Injective η
  active : ∀ j, ∀ a ∈ L j, ∃ x, η x = a
  simple : ∀ j, (L j).Nodup
  long : ∀ j, 3 ≤ (L j).length
  edge : ∀ ⦃j x y⦄, Border (L j) (η x) (η y) → G.Adj x y
  cover : ∀ ⦃x y⦄, G.Adj x y → ∃ j, Border (L j) (η x) (η y)
  pair : ∀ ⦃j x y⦄, Border (L j) (η x) (η y) →
    ∃! k, Border (L k) (η x) (η y) ∧ k ≠ j
  link : ∀ ⦃x y z⦄, G.Adj x y → G.Adj x z →
    EqvGen (fun u v => ∃ j, Border (L j) (η x) u ∧ Border (L j) (η x) v) (η y) (η z)

namespace Listing
variable {η : V → A} {M : J → List A} (D : Listing G η M)
include D

theorem used (j : J) : ∃ x y, Border (M j) (η x) (η y) := by
  have long := D.long j
  obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil (M j) (by intro h; simp [h] at long)
  obtain ⟨b,e⟩ := Next.out (by omega) ha
  obtain ⟨x,rfl⟩ := D.active j a ha
  obtain ⟨y,rfl⟩ := D.active j b e.right
  exact ⟨x,y,.inl e⟩

theorem turn {j : J} {x y : V} (h : Border (M j) (η x) (η y)) :
    ∃! z, Border (M j) (η x) (η z) ∧ z ≠ y := by
  obtain ⟨a,⟨ha,ne⟩,unique⟩ := Border.turn (D.simple j) (D.long j) h
  obtain ⟨z,rfl⟩ := D.active _ _ ha.right
  exact ⟨z,⟨ha,fun e => ne (congrArg η e)⟩,
    fun _ e => D.inj (unique _ ⟨e.1,D.inj.ne e.2⟩)⟩

/-- Pull a chain between labels back through the injection. -/
theorem lift {R : A → A → Prop} (s : ∀ a b, R a b → ∃ j, a ∈ M j ∧ b ∈ M j)
    {x y : V} (h : EqvGen R (η x) (η y)) : EqvGen (fun u v => R (η u) (η v)) x y := by
  refine lift_chain (fun a v => η v = a) ?_ ?_ h rfl rfl
  · intro _ u v hu hv
    have eq := D.inj (hu.trans hv.symm)
    subst v
    exact .refl _
  intro a b e
  obtain ⟨j,ha,hb⟩ := s _ _ e
  obtain ⟨u,rfl⟩ := D.active j a ha
  obtain ⟨v,rfl⟩ := D.active j b hb
  exact ⟨u,v,rfl,rfl,.rel _ _ e⟩

theorem polygon {j : J} {x y z t : V} (h : Border (M j) (η x) (η y))
    (k : Border (M j) (η z) (η t)) :
    EqvGen (fun u v => Border (M j) (η u) (η v)) x z :=
  D.lift (R := Border (M j)) (fun _ _ e => ⟨j,e.left,e.right⟩) (Border.chain h.left k.left)

theorem corner {x y z : V} (h : G.Adj x y) (k : G.Adj x z) :
    EqvGen (fun u v => ∃ j, Border (M j) (η x) (η u) ∧ Border (M j) (η x) (η v)) y z :=
  D.lift (R := fun u v => ∃ j, Border (M j) (η x) u ∧ Border (M j) (η x) v)
    (fun _ _ ⟨j,hu,hv⟩ => ⟨j,hu.right,hv.right⟩) (D.link h k)

def tiles : Tiles G J where
  side j x y := Border (M j) (η x) (η y)
  symm _ _ _ := Border.symm
  edge := D.edge
  cover := D.cover
  used := D.used
  other := D.pair
  turn _ _ _ := D.turn
  polygon _ _ _ _ _ := D.polygon
  link _ _ _ := D.corner

#print axioms Listing
#print axioms used
#print axioms turn
#print axioms lift
#print axioms polygon
#print axioms corner
#print axioms tiles

end Listing
end GNRS.Depth
