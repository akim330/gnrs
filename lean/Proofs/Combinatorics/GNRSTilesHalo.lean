module

public import Proofs.Combinatorics.GNRSTilesPuncture
public import Proofs.Combinatorics.GNRSTilesSystem

/-!
# A halo cut inside an active cell

Every active edge on the closed side belongs to the tile. All
other active edges belong to the remaining graph and both ends
survive on the society side. The latter graph can restore genuine
edges omitted from the old society.
-/

@[expose] public section

noncomputable section
open scoped Classical
namespace GNRS
open SimpleGraph Disc Column Depth Depth.Surface Round Flat Tiles

universe u
variable {V : Type u} [Fintype V] {G P E : SimpleGraph V} {L M N : List V}
  {S T Z K R : Set V} {D : Rotation P}
  {n d i j : ℕ} {U : Channel P n d}

namespace Flat.Halo

variable (h : Halo G Z K R D N) (conn : Biconnected P K)

/-- Reopening the inside rim M of the original annulus now gives
a complete collar for the active society. -/
theorem collar (ring : Tiles.Ring (h.sheet conn).graph h.core N M)
    (sub : K ⊆ T)
    (ok : ∀ x ∈ T, ∀ y ∈ T, E.Adj x y → G.Adj x y ∧ x ∉ Z ∧ y ∉ Z) :
    Collar E T M (h.sheet conn).graph h.core N h.rest (T ∩ h.society) := by
  refine ⟨ring.swap,?_,?_,?_⟩
  · refine Set.Subset.antisymm (Set.union_subset (fun _ m => sub m.1) Set.inter_subset_left) ?_
    intro x hx
    by_cases u : x ∈ h.core
    · exact .inl u
    exact .inr ⟨hx,h.society_iff.mpr (.inl u)⟩
  · ext x
    exact ⟨fun ⟨a,_,c⟩ => (h.society_iff.mp c).resolve_left (not_not.mpr a),
      fun b => ⟨h.rim b,sub (h.rim b).1,h.in_society b⟩⟩
  intro x hx y hy e
  obtain ⟨g,a,b⟩ := ok x hx y hy e
  by_cases m : h.closed.Adj x y
  · exact .inl ((h.sheet_adj conn).mpr (.inl m))
  have f : h.rest.Adj x y := ⟨⟨g,fun q => m q.1⟩,a,b⟩
  exact .inr ⟨⟨hx,h.before f⟩,⟨hy,h.before f.symm⟩,f⟩

/-- The new society may be used on every old cell subset. -/
theorem rest_real (x y : V) (e : h.rest.Adj x y) :
    G.Adj x y ∧ x ∉ Z ∧ y ∉ Z := ⟨e.1.1,e.2⟩
end Flat.Halo
end GNRS
