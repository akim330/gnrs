import Proofs.Combinatorics.GNRSDepthDisk

/-!
# Polygonal surfaces before the holes are capped

Index each polygon independently, allowing the two sides of an
edge to be read in either direction. The directed side set of the
underlying simple graph counts each edge twice. An exposed side
is one on which only one incident face is present. The integer d
in the Euler equation is the Euler genus plus the number of open
boundary components. This quantity is convenient when gluing
an untwisted or twisted band to a disk.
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


/-- The two possible directions between the endpoints of a side. -/
def Ends (x y u v : V) : Prop := (x = u ∧ y = v) ∨ (x = v ∧ y = u)

/-- Adjacency in the union of polygon sides. -/
def Side (P : J → V → V → Prop) (x y : V) := ∃ j, P j x y

/-- The two darts of each side are counted separately. -/
def arrows (P : J → V → V → Prop) := {p : V × V | Side P p.1 p.2}

/-- Boundary sides are characterized by a single incident polygon. -/
def Exposed (P : J → V → V → Prop) (x y : V) := ∃! j, P j x y

/-- Link connection through one incident polygon. -/
def Angle (P : J → V → V → Prop) (x y z : V) := ∃ j, P j x y ∧ P j x z

/-- An unorientated polygonal mesh on a possibly larger ambient
vertex type. Connectivity is asserted on S. Each edge belongs to
one or two polygons, and no polygon repeats a vertex. -/
structure Mesh (S : Set V) (P : J → V → V → Prop) (d : ℕ) : Prop where
  finite : Finite J
  symm : ∀ ⦃i x y⦄, P i x y → P i y x
  inside : ∀ ⦃i x y⦄, P i x y → x ∈ S
  distinct : ∀ ⦃i x y⦄, P i x y → x ≠ y
  used : ∀ i, ∃ x y, P i x y
  turn : ∀ ⦃i x y⦄, P i x y → ∃! z, P i x z ∧ z ≠ y
  polygon : ∀ ⦃i x y z t⦄, P i x y → P i z t → EqvGen (P i) x z
  pair : ∀ ⦃x y i j k⦄, P i x y → P j x y → P k x y → j ≠ i → k ≠ i → j = k
  link : ∀ ⦃x y z⦄, Side P x y → Side P x z → EqvGen (Angle P x) y z
  inhabited : S.Nonempty
  connected : ∀ ⦃x y⦄, x ∈ S → y ∈ S → EqvGen (Side P) x y
  euler : 2*S.ncard + 2*Nat.card J + 2*d = (arrows P).ncard + 4

theorem Exposed.side (h : Exposed P x y) : Side P x y := h.exists

namespace Mesh
variable (M : Mesh S P d)
include M

theorem reverse : Side P x y → Side P y x := fun ⟨i,h⟩ => ⟨i,M.symm h⟩

theorem first : Side P x y → x ∈ S := fun ⟨_,h⟩ => M.inside h

theorem last (h : Side P x y) : y ∈ S := M.first (M.reverse h)

theorem ne : Side P x y → x ≠ y := fun ⟨_,h⟩ => M.distinct h

theorem border (h : Exposed P x y) : Exposed P y x := by
  obtain ⟨i,hi,one⟩ := h
  exact ⟨i,M.symm hi,fun j hj => one j (M.symm hj)⟩

theorem other (h : P i x y) (off : ¬ Exposed P x y) : ∃! j, P j x y ∧ j ≠ i := by
  have ex : ∃ j, P j x y ∧ j ≠ i := by
    by_contra! bad
    exact off ⟨i,h,bad⟩
  obtain ⟨j,hj,ne⟩ := ex
  exact ⟨j,⟨hj,ne⟩,fun _ e => M.pair h e.1 hj e.2 ne⟩

#print axioms Ends
#print axioms Side
#print axioms arrows
#print axioms Exposed
#print axioms Angle
#print axioms Mesh
#print axioms Exposed.side
#print axioms reverse
#print axioms first
#print axioms last
#print axioms ne
#print axioms border
#print axioms other

end Mesh
end GNRS.Depth
