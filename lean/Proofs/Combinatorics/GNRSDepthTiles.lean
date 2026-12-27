import Proofs.Combinatorics.GNRSDepthPatch

/-!
# Polygon data for a closed cellular graph

A face has an undirected boundary. Every edge is incident with
two distinct faces, and at each vertex on a face there are exactly
two neighboring vertices of the face. The links and the faces
are connected. No coherent orientation of the faces is required.
This form also accepts polygons glued along twisted sides.
-/

noncomputable section
open scoped Classical
namespace GNRS.Depth
open SimpleGraph Vortex

universe u
variable {V : Type u}

variable {J A B : Type*} {G : SimpleGraph V}
open Relation


/-- Lift a relation on a set of labels to the flags above them.
A single step admits some lift, and any two lifts over one point
are connected. Intermediate labels need no default choice. -/
theorem lift_chain {R : A → A → Prop} {S : B → B → Prop} (p : A → B → Prop)
    (vertical : ∀ x i j, p x i → p x j → EqvGen S i j)
    (edge : ∀ x y, R x y → ∃ i j, p x i ∧ p y j ∧ EqvGen S i j)
    {x y : A} (h : EqvGen R x y) {i j : B} (hi : p x i) (hj : p y j) :
    EqvGen S i j := by
  have go (a b : A) (r : EqvGen R a b) :
      a = b ∨ ∃ u v, p a u ∧ p b v ∧ EqvGen S u v := by
    induction r with
    | rel a b e => exact .inr (edge a b e)
    | refl => exact .inl rfl
    | symm _ _ _ ih =>
      rcases ih with rfl | ⟨u,v,hu,hv,path⟩
      · exact .inl rfl
      exact .inr ⟨v,u,hv,hu,.symm _ _ path⟩
    | trans a b c _ _ ih jh =>
      rcases ih with rfl | ⟨u,v,hu,hv,path⟩
      · exact jh
      rcases jh with rfl | ⟨w,z,hw,hz,other⟩
      · exact .inr ⟨u,v,hu,hv,path⟩
      exact .inr ⟨u,z,hu,hz,.trans _ _ _ path (.trans _ _ _ (vertical b v w hv hw) other)⟩
  rcases go x y h with rfl | ⟨u,v,hu,hv,path⟩
  · exact vertical x i j hi hj
  exact .trans _ _ _ (vertical x i u hi hu) (.trans _ _ _ path (vertical y v j hv hj))

/-- Each incidence has a unique other face and a unique other
neighbor around that face. This is a simple boundary model, so
neither a self-paired side nor a repeated vertex is required. -/
structure Tiles (G : SimpleGraph V) (J : Type*) where
  side : J → V → V → Prop
  symm : ∀ ⦃j x y⦄, side j x y → side j y x
  edge : ∀ ⦃j x y⦄, side j x y → G.Adj x y
  cover : ∀ ⦃x y⦄, G.Adj x y → ∃ j, side j x y
  /-- Each tile has at least one side. -/
  used : ∀ j, ∃ x y, side j x y
  /-- Across a given edge. -/
  other : ∀ ⦃j x y⦄, side j x y → ∃! l, side l x y ∧ l ≠ j
  /-- Around one vertex in a given tile. -/
  turn : ∀ ⦃j x y⦄, side j x y → ∃! z, side j x z ∧ z ≠ y
  /-- All vertices of a tile can be reached along its sides. -/
  polygon : ∀ ⦃j x y z t⦄, side j x y → side j z t → EqvGen (side j) x z
  /-- Neighbors of a vertex are linked through consecutive corners. -/
  link : ∀ ⦃x y z⦄, G.Adj x y → G.Adj x z →
    EqvGen (fun u v => ∃ j, side j x u ∧ side j x v) y z

#print axioms lift_chain
#print axioms Tiles

end GNRS.Depth
