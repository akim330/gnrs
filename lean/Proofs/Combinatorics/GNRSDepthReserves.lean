module

public import Proofs.Combinatorics.GNRSDepthReserve

/-!
# Splitting every conflicting internal edge at once

Iterate over a finite set of requested ordered pairs. The two
directions of one edge may both be requested. Unused midpoint
names stay outside the mesh, so the next split is always legal.
-/

@[expose] public section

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


namespace Reserved
variable {U : Set (Reserve V)} {B : J → Reserve V → Reserve V → Prop}
  (R : Reserved S P d A U B) [Finite V]

include R in
theorem add (free : (x,y) ∉ A) (off : ¬Exposed P x y)
    (existsEdge : Side B (original x) (original y)) :
    Reserved S P d (insert (x,y) A) (insert (.inr (x,y)) U)
      (splitEdge B (original x) (original y) (.inr (x,y))) := by
  have fresh : Sum.inr (x,y) ∉ U := fun h => free (R.names _ h)
  have internal := mt (R.original_border x y).mp off
  refine ⟨R.mesh.subdivide existsEdge fresh,?_,?_,?_,?_⟩
  · intro v
    rw [Set.mem_insert_iff,R.members]
    exact or_iff_right (by intro h; cases h)
  · rintro p (h|h)
    · exact .inl (Sum.inr.inj h)
    exact .inr (R.names _ h)
  · intro u v
    have a : original u ≠ Sum.inr (x,y) := fun h => by cases h
    have b : original v ≠ Sum.inr (x,y) := fun h => by cases h
    rw [Split.sides,Split.both a b,R.sides,selected_insert]
    tauto
  intro u v
  rw [R.mesh.split_border fresh internal,R.border]

theorem all (M : Mesh S P d) (A : Set (V × V))
    (off : ∀ p ∈ A, ¬Exposed P p.1 p.2) :
    ∃ U B, Reserved S P d A U B := by
  induction A, Set.toFinite A using Set.Finite.induction_on with
  | empty => exact ⟨_,_,start M⟩
  | @insert p A free _ ih =>
    obtain ⟨U,B,r⟩ := ih (fun t h => off t (.inr h))
    obtain ⟨x,y⟩ := p
    by_cases e : Side B (original x) (original y)
    · exact ⟨_,_,r.add free (off _ (.inl rfl)) e⟩
    exact ⟨_,_,r.skip e⟩

end Reserved
end GNRS.Depth
