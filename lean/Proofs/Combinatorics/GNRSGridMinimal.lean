import Proofs.Combinatorics.GNRSGridTight

/-!
# Edge-minimal spanning subgraphs retaining paths

A path on a specified vertex set persists when every edge used by
the path survives. In particular an edge with an endpoint off that
set can be deleted. Linkages lift to larger graphs with unchanged
paths, so vertex-disjointness is preserved without a rerouting.
-/

namespace GNRS.Grid
open SimpleGraph
universe u
variable {V : Type u} {G H : SimpleGraph V} {Q S T : Set V} {k : ℕ} {x y : V}

/-- Every graph property that holds on a finite graph holds on some
spanning subgraph where deleting any single edge destroys it. -/
theorem edge_minimal [Fintype V] (P : SimpleGraph V → Prop) (h : P G) :
    ∃ H ≤ G, P H ∧ ∀ x y, H.Adj x y → ¬ P (H.deleteEdges {s(x,y)}) := by
  obtain ⟨H,le,minimal⟩ := exists_minimal_le_of_wellFoundedLT P G h
  refine ⟨H,le,minimal.1,?_⟩
  intro x y xy keep
  have sub := minimal.le_of_le keep (deleteEdges_le _)
  exact (deleteEdges_adj.mp (sub xy)).2 rfl

/-- The same path in a larger graph has exactly the original support. -/
lemma PathSet.mono (p : PathSet G Q) (le : G ≤ H) : PathSet H Q := by
  obtain ⟨x,y,w,path,rfl⟩ := p
  exact ⟨x,y,w.mapLe le,path.mapLe le,by rw [Walk.support_mapLe_eq_support]⟩

/-- All the edges of a path have both endpoints in its support. -/
lemma PathSet.delete (p : PathSet G Q) (miss : ¬ (x ∈ Q ∧ y ∈ Q)) :
    PathSet (G.deleteEdges {s(x,y)}) Q := by
  obtain ⟨a,b,w,path,rfl⟩ := p
  have avoid : ∀ e ∈ w.edges, e ∉ ({s(x,y)} : Set (Sym2 V)) := by
    rintro e he rfl
    exact miss ⟨w.fst_mem_support_of_mem_edges he,w.snd_mem_support_of_mem_edges he⟩
  refine ⟨a,b,w.toDeleteEdges _ avoid,path.toDeleteEdges G _ avoid,?_⟩
  simp only [Walk.toDeleteEdges,Walk.support_transfer]

/-- Lift the entire family of paths, retaining all the endpoints and
supports. No assumptions on how the terminal sets intersect are needed. -/
lemma Linkage.mono (p : Linkage G S T k) (le : G ≤ H) : Linkage H S T k := by
  obtain ⟨a,b,w,path,apart⟩ := p
  refine ⟨a,b,fun i => (w i).mapLe le,fun i =>
    ⟨(path i).1,(path i).2.1,(path i).2.2.mapLe le⟩,?_⟩
  simpa only [Walk.support_mapLe_eq_support] using apart

#print axioms edge_minimal
#print axioms PathSet.mono
#print axioms PathSet.delete
#print axioms Linkage.mono

/-- Keep the specified paths and the size of a linkage. On a minimal
such graph, deletion of any edge outside the paths destroys the
linkage. Menger then supplies a separator witnessing the failure. -/
lemma minimal_linkage [Fintype V] {t h : ℕ} {Q : Fin h → Set V}
    (men : Menger.{u}) (paths : ∀ i, PathSet G (Q i)) (link : Linkage G S T t) :
    ∃ H ≤ G, (∀ i, PathSet H (Q i)) ∧ Linkage H S T t ∧ Critical H S T Q t := by
  obtain ⟨H,le,⟨keep,linked⟩,essential⟩ := edge_minimal
    (fun H => (∀ i, PathSet H (Q i)) ∧ Linkage H S T t)
    (G := G) ⟨paths,link⟩
  refine ⟨H,le,keep,linked,?_⟩
  intro x y edge outside
  by_contra none
  apply essential x y edge
  refine ⟨fun j => (keep j).delete (fun h => outside j h.1 h.2),men ?_⟩
  intro A B sep left right
  exact le_of_not_gt fun small => none ⟨A,B,sep,left,right,small⟩

#print axioms minimal_linkage
end GNRS.Grid
