import Proofs.Combinatorics.GNRSDepthSeam

/-!
# A polygonal surface on the labels of the original graph

The host type may also contain vertices inserted on repeated
chords. The public edges refer to genuine unsubdivided edges at
the original labels. The exposed sides are exactly those of the
prescribed cyclic holes, without any ghost vertices on the holes.
No consistent orientation of the mesh is required.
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


/-- An undirected rim side on one of the listed holes. -/
def Rim (R : Set (List V)) (x y : V) := ∃ L ∈ R, Border L x y

theorem rim_one {L : List V} : Rim {L} x y ↔ Border L x y := by simp [Rim]

/-- A surface with open perimeters R, on the original vertex set
S. The Euler parameter d counts genus plus the number of holes.
Regularity of the hole listings is imposed when sealing them. -/
structure Surface (S : Set V) (R : Set (List V)) (d : ℕ) where
  W : Type u
  finite : Finite W
  I : Type u
  label : V → W
  injective : Function.Injective label
  base : Set W
  sides : I → W → W → Prop
  mesh : Mesh base sides d
  exact : ∀ x, label x ∈ base ↔ x ∈ S
  border : ∀ a b, Exposed sides a b ↔ ∃ x y, label x = a ∧ label y = b ∧ Rim R x y

namespace Surface
variable (A : Surface S R d)

/-- The incidences among the original vertices, allowing additional
drawing edges as well as any originally prescribed adjacencies. -/
def Edge (x y : V) := Side A.sides (A.label x) (A.label y)

theorem open_iff : Exposed A.sides (A.label x) (A.label y) ↔ Rim R x y := by
  rw [A.border]
  refine ⟨?_,fun h => ⟨x,y,rfl,rfl,h⟩⟩
  rintro ⟨u,v,a,b,h⟩
  exact A.injective a ▸ A.injective b ▸ h

theorem listed (h : Rim R x y) : A.Edge x y := (A.open_iff.mpr h).side

theorem first (h : A.Edge x y) : x ∈ S := (A.exact x).mp (A.mesh.first h)
theorem last (h : A.Edge x y) : y ∈ S := (A.exact y).mp (A.mesh.last h)

theorem shared (T : Set V) :
    A.base ∩ (A.label '' T) = A.label '' (S ∩ T) := by
  ext a
  constructor
  · rintro ⟨h,x,g,rfl⟩
    exact ⟨x,⟨(A.exact x).mp h,g⟩,rfl⟩
  rintro ⟨x,⟨h,g⟩,rfl⟩
  exact ⟨(A.exact x).mpr h,Set.mem_image_of_mem _ g⟩

theorem together :
    overlap A.sides (Promote A.label Q) = Prod.map A.label A.label ''
      {p : V × V | Rim R p.1 p.2 ∧ Exposed Q p.1 p.2} := by
  ext ⟨a,b⟩
  constructor
  · rintro ⟨m,k⟩
    change Exposed A.sides a b at m
    obtain ⟨x,y,rfl,rfl,h⟩ := (A.border _ _).mp m
    exact ⟨(x,y),⟨h,(Promote.at_border A.injective).mp k⟩,rfl⟩
  rintro ⟨⟨x,y⟩,⟨h,k⟩,e⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  exact ⟨A.open_iff.mpr h,(Promote.at_border A.injective).mpr k⟩

#print axioms Rim
#print axioms rim_one
#print axioms Surface
#print axioms Edge
#print axioms open_iff
#print axioms listed
#print axioms first
#print axioms last
#print axioms shared
#print axioms together

end Surface
end GNRS.Depth
