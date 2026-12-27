import Proofs.Combinatorics.GNRSDepthCap
import Proofs.Combinatorics.GNRSDepthCenter
import Proofs.Combinatorics.GNRSDiscEmbedding

/-!
# The graph outside a disk or an assembled region

The exterior keeps only non-apex edges. At the rim, an edge of the
disk stays assigned to the disk. Other edges between ports remain
available to the exterior. The boundary hypothesis supplies exactly
what is needed to apply this rule also to an assembled region.
-/

noncomputable section
open scoped Classical
namespace GNRS.Depth
open SimpleGraph Vortex

universe u
variable {V : Type u}

open Structure
variable {G H : SimpleGraph V} {Z D S C : Set V} {a n k : ℕ}
  {f : Fin n → V} {x y : V}


/-- Remainder after assigning the interior edges to H. -/
def outside (G : SimpleGraph V) (Z D : Set V) (H : SimpleGraph V) :=
  Steiner.internal (G \ Steiner.internal H D) Zᶜ

/-- Vertex set of the exterior, including the ordered ports. -/
def exterior (D : Set V) (f : Fin n → V) := Dᶜ ∪ Set.range f

/-- The only required local incidence rule, without any planarity
or connectivity assumption on the two sides. -/
def Boundary (G : SimpleGraph V) (Z D : Set V) (f : Fin n → V) (H : SimpleGraph V) :=
  ∀ x ∈ D, x ∉ Set.range f → ∀ y ∉ Z, G.Adj x y → y ∈ D ∧ H.Adj x y

namespace Boundary
variable (b : Boundary G Z D f H) (contain : Set.range f ⊆ S)

include b in
theorem on_exterior (e : (outside G Z D H).Adj x y) : x ∈ exterior D f := by
  by_cases xd : x ∈ D
  · refine .inr (by_contra fun off => ?_)
    obtain ⟨yd,h⟩ := b x xd off y e.2.2 e.1.1
    exact e.1.2 ⟨h,xd,yd⟩
  exact .inl xd

include contain in
theorem belongs (hx : x ∈ unionCells S (fun _ : Fin 1 => exterior D f))
    (xd : x ∈ D) : x ∈ S := by
  rcases hx with h | ⟨_,h⟩
  · exact h
  exact contain (h.resolve_left (fun e => e xd))

include b contain in
theorem edges (x : V) (hx : x ∈ unionCells S (fun _ : Fin 1 => exterior D f) \ Z)
    (y : V) (hy : y ∈ unionCells S (fun _ : Fin 1 => exterior D f) \ Z)
    (e : G.Adj x y) :
    (x ∈ S ∧ y ∈ S ∧ H.Adj x y) ∨
      x ∈ exterior D f ∧ y ∈ exterior D f ∧ (outside G Z D H).Adj x y := by
  by_cases placed : (Steiner.internal H D).Adj x y
  · exact .inl ⟨belongs contain hx.1 placed.2.1,belongs contain hy.1 placed.2.2,placed.1⟩
  have ext : (outside G Z D H).Adj x y := ⟨⟨e,placed⟩,hx.2,hy.2⟩
  exact .inr ⟨b.on_exterior ext,b.on_exterior ext.symm,ext⟩

/-- Every old hole of the future patch is entirely inside the
compressed region. -/
theorem interior
    (h : Flap G Set.univ (unionCells S (fun _ : Fin 1 => exterior D f) ∪ Z) C)
    (hx : x ∈ C) : x ∈ D \ S ∧ x ∉ Set.range f ∧ x ∉ Z := by
  have off := (h.sub hx).2
  have out : x ∉ exterior D f := fun e => off (.inl (.inr ⟨0,e⟩))
  exact ⟨⟨by_contra (fun m => out (.inl m)),fun m => off (.inl (.inl m))⟩,
    fun m => out (.inr m),fun m => off (.inr m)⟩

#print axioms outside
#print axioms exterior
#print axioms Boundary
#print axioms on_exterior
#print axioms belongs
#print axioms edges
#print axioms interior

end Boundary
end GNRS.Depth
