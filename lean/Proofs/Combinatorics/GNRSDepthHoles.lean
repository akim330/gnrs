import Proofs.Combinatorics.GNRSDepthNetwork

/-!
# The small holes remain separate flaps

The old flaps outside the union of all cells and the base can
contact that union only at the base or at an apex. Both stay in
the center, so no old flap merges with a trimmed region. The
completed base clique already contains each non-apex attachment.
-/

noncomputable section
open scoped Classical
namespace GNRS.Depth
open SimpleGraph Vortex

universe u
variable {V : Type u}

variable {G : SimpleGraph V} {a g p k : ℕ}


namespace Patch
variable {P : Patch G a g p k} {i j : Fin P.q} {x y : V}


namespace Trim
variable (U : Trim P)

open Structure
variable {C : Set V}


theorem retained : P.Y ∪ P.Z ⊆ U.center :=
  Set.union_subset_union U.ordinary (Set.Subset.refl _)

theorem subset : U.center ⊆ unionCells P.Y P.cell ∪ P.Z :=
  Set.union_subset_union U.main_cells (Set.Subset.refl _)

/-- Old outside flaps cannot gain a route through an omitted
vortex vertex. -/
theorem persists (h : Flap G Set.univ (unionCells P.Y P.cell ∪ P.Z) C) :
    Flap G Set.univ U.center C := by
  refine ⟨fun _ hx => ⟨Set.mem_univ _,fun m => (h.sub hx).2 (U.subset m)⟩,h.conn,?_⟩
  intro x hx y hy e
  apply h.closed x hx y _ e
  refine ⟨hy.1,?_⟩
  rintro (hm | hz)
  · have off : y ∉ P.Z := fun z => hy.2 (.inr z)
    have base := (P.holes C h).1 (show y ∈ rim G (unionCells P.Y P.cell) C \ P.Z from
      ⟨⟨hm,x,hx,e.symm⟩,off⟩)
    exact hy.2 (U.retained (.inl base))
  exact hy.2 (.inr hz)

theorem classify (h : Flap G Set.univ U.center C) :
    Flap G Set.univ (unionCells P.Y P.cell ∪ P.Z) C ∨ C ⊆ unionCells P.Y P.cell := by
  by_cases sub : C ⊆ unionCells P.Y P.cell
  · exact .inr sub
  obtain ⟨x,hx,off⟩ := Set.not_subset.mp sub
  have out : x ∈ Set.univ \ (unionCells P.Y P.cell ∪ P.Z) :=
    ⟨Set.mem_univ _,fun m => (h.sub hx).2 (.inr (m.resolve_left off))⟩
  obtain ⟨D,hd,xd⟩ := Flap.exists_mem G out
  have eq : C = D := by
    by_contra ne
    exact Set.disjoint_left.mp (h.disjoint (U.persists hd) ne) hx xd
  exact .inl (eq.symm ▸ hd)

theorem hole_bound [Finite V]
    (h : Flap G Set.univ (unionCells P.Y P.cell ∪ P.Z) C) :
    U.graph.IsClique (rim G U.center C) ∧ (rim G U.center C).ncard ≤ a + 3 := by
  let A := rim G (unionCells P.Y P.cell) C \ P.Z
  obtain ⟨base,small,complete⟩ := P.holes C h
  have sub : rim G U.center C ⊆ A ∪ P.Z := by
    rintro x ⟨hx,hit⟩
    by_cases hz : x ∈ P.Z
    · exact .inr hz
    exact .inl ⟨⟨(U.subset hx).resolve_right hz,hit⟩,hz⟩
  have clique : U.network.IsClique A :=
    fun _ hx _ hy ne => U.base ⟨complete hx hy ne,base hx,base hy⟩
  refine ⟨fill_clique clique sub,?_⟩
  exact (Set.ncard_le_ncard sub).trans ((Set.ncard_union_le _ _).trans
    ((Nat.add_le_add small P.apices).trans_eq (Nat.add_comm _ _)))

#print axioms retained
#print axioms subset
#print axioms persists
#print axioms classify
#print axioms hole_bound

end Trim
end Patch
end GNRS.Depth
