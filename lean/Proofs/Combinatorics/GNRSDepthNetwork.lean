import Proofs.Combinatorics.GNRSDepthPeel

/-!
# Completing the retained graph

Use all base edges between ordinary vertices and complete each
widened panel to a clique. This covers every required retained edge.
Edges incident with apices will be added separately in the central
piece. No completion enters the graph on which a depth bound or
excluded minor is tested.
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


/-- The graph used before restoring apices. Vertices outside the
retained set are isolated. -/
def network : SimpleGraph V where
  Adj x y := x ≠ y ∧ ((Steiner.internal P.F P.Y).Adj x y ∨
    ∃ i b, x ∈ U.panel i b ∧ y ∈ U.panel i b)
  symm := ⟨by
    rintro x y ⟨ne,e | ⟨i,b,xm,ym⟩⟩
    · exact ⟨ne.symm,.inl e.symm⟩
    exact ⟨ne.symm,.inr ⟨i,b,ym,xm⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Ambient graph used for the central piece. -/
def graph := Structure.fill U.network P.Z

theorem base : Steiner.internal P.F P.Y ≤ U.network :=
  fun _ _ e => ⟨e.ne,.inl e⟩

theorem clique (i : Fin P.q) (b : Fin (P.n i)) : U.network.IsClique (U.panel i b) :=
  fun _ hx _ hy ne => ⟨ne,.inr ⟨i,b,hx,hy⟩⟩

theorem on_cell (hx : x ∈ U.live i) (hy : y ∈ U.live i) (e : (P.vortex i).Adj x y) :
    U.network.Adj x y := by
  obtain ⟨b,xi,yi⟩ := (U.part i).edge hx.2 hy.2 e
  exact U.clique i b ⟨hx.1,(U.part i).original _ xi⟩
    ⟨hy.1,(U.part i).original _ yi⟩ e.ne

theorem on_main (hx : x ∈ U.main \ P.Z) (hy : y ∈ U.main \ P.Z) (e : G.Adj x y) :
    U.network.Adj x y := by
  rcases P.edges x ⟨U.main_cells hx.1,hx.2⟩ y ⟨U.main_cells hy.1,hy.2⟩ e with
    ⟨xi,yi,h⟩ | ⟨i,xi,yi,h⟩
  · exact U.base ⟨h,xi,yi⟩
  exact U.on_cell ((U.live_iff xi).mp hx.1) ((U.live_iff yi).mp hy.1) h

theorem covers (x : V) (hx : x ∈ U.center) (y : V) (hy : y ∈ U.center) (e : G.Adj x y) :
    U.graph.Adj x y := by
  refine ⟨e.ne,?_⟩
  by_cases h : x ∈ P.Z ∨ y ∈ P.Z
  · exact .inr h
  obtain ⟨xn,yn⟩ := not_or.mp h
  exact .inl (U.on_main ⟨hx.resolve_right xn,xn⟩ ⟨hy.resolve_right yn,yn⟩ e)

/-- A panel is entirely at one pole. Its only ordinary vertices
are perimeter sites of that pole. -/
theorem contact {b : Fin (P.n i)} (hx : x ∈ U.panel i b) (hy : x ∈ P.Y) : x ∈ P.T := by
  obtain ⟨b,hb⟩ := P.meets _ _ hx.1 hy
  exact hb ▸ (P.site i b).property

#print axioms network
#print axioms graph
#print axioms base
#print axioms clique
#print axioms on_cell
#print axioms on_main
#print axioms covers
#print axioms contact

end Trim
end Patch
end GNRS.Depth
