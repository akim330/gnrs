module

public import Proofs.Combinatorics.GNRSGridPassage
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

/-!
# Turning disjoint exterior passages into grid branches

Each passage indexed by an ordered pair belongs to the branch at
its first index. Joining it to the first path keeps the branch
connected. Its last vertex has a neighbor on the second path, giving
the required edge of the model. Pairs of paths already joined by an
edge need no passage, so their assigned sets can be ignored.
-/

@[expose] public section

namespace GNRS.Grid
open SimpleGraph
variable {V ι : Type*} {G : SimpleGraph V} {S T C W : Set V}

/-- Connectedness depends only on the presence of the path edges. -/
private lemma connects (p : PathSet G S) : (G.induce S).Connected := by
  obtain ⟨_,_,q,_,rfl⟩ := p
  exact q.connected_induce_support

/-- Join a passage to its starting set and retain its last edge as
a contact with the ending set. -/
private lemma attach (base : (G.induce S).Connected)
    (p : Passage G W (Near G S) (Near G T) C) :
    (G.induce (S ∪ C)).Connected ∧ Touch G C T := by
  obtain ⟨_,a,⟨x,hx,xa⟩,b,⟨y,hy,yb⟩,q,_,rfl⟩ := p
  exact ⟨connected_induce_union base.preconnected q.connected_induce_support.preconnected
    hx q.start_mem_support xa,b,q.end_mem_support,y,hy,yb.symm⟩

/-- The new branch of `i` contains the original path and the
interiors of all required passages starting at it. -/
private def branch (G : SimpleGraph V) (P : ι → Set V) (U : ι × ι → Set V) (i : ι) :
    Set V := P i ∪ {z | ∃ j, i ≠ j ∧ ¬ Touch G (P i) (P j) ∧ z ∈ U (i,j)}

variable {P : ι → Set V} {U : ι × ι → Set V}
  (paths : ∀ i, PathSet G (P i))
  (apart : ∀ i j, i ≠ j → Disjoint (P i) (P j))
  (disjoint : ∀ e f, e ≠ f → Disjoint (U e) (U f))
  (routes : ∀ i j, i ≠ j → ¬ Touch G (P i) (P j) →
    Passage G (Outside P) (Near G (P i)) (Near G (P j)) (U (i,j)))

include paths routes in
/-- Every point can be joined to a fixed root inside a connected
subset consisting of the base path and at most one extension. -/
private lemma connected_branch (i : ι) :
    (G.induce (branch G P U i)).Connected := by
  have base := connects (paths i)
  obtain ⟨⟨x,hx⟩⟩ := base.nonempty
  apply induce_connected_of_patches x (Or.inl hx)
  rintro z (hz | ⟨j,ne,far,hz⟩)
  · exact ⟨P i,Set.subset_union_left,hx,hz,base.preconnected _ _⟩
  have ext := (attach base (routes i j ne far)).1
  refine ⟨P i ∪ U (i,j),?_,Or.inl hx,Or.inr hz,ext.preconnected _ _⟩
  exact Set.union_subset Set.subset_union_left fun _ h => Or.inr ⟨j,ne,far,h⟩

include apart disjoint routes in
/-- A base path is disjoint from every used passage. Two extensions
belonging to different branches have distinct first indices. -/
private lemma disjoint_branch (i j : ι) (ne : i ≠ j) :
    Disjoint (branch G P U i) (branch G P U j) := by
  apply Set.disjoint_left.mpr
  rintro z (hi | ⟨a,ia,fa,ha⟩) (hj | ⟨b,jb,fb,hb⟩)
  · exact Set.disjoint_left.mp (apart i j ne) hi hj
  · exact (routes j b jb fb).1 hb i hi
  · exact (routes i a ia fa).1 ha j hj
  · exact Set.disjoint_left.mp (disjoint (i,a) (j,b) (fun e => ne (congrArg Prod.fst e))) ha hb

include paths routes in
/-- Use an existing edge if possible. Otherwise use the last edge
from the attached passage to the second base path. -/
private lemma touch_branch (i j : ι) (ne : i ≠ j) :
    Touch G (branch G P U i) (branch G P U j) := by
  by_cases direct : Touch G (P i) (P j)
  · obtain ⟨x,hx,y,hy,xy⟩ := direct
    exact ⟨x,Or.inl hx,y,Or.inl hy,xy⟩
  obtain ⟨x,hx,y,hy,xy⟩ := (attach (connects (paths i)) (routes i j ne direct)).2
  exact ⟨x,Or.inr ⟨j,ne,direct,hx⟩,y,Or.inl hy,xy⟩

/-- The ordered passages supply all the edges of a square grid.
There is no lower bound on `n`, and unused sets in `U` may be empty. -/
theorem grid_of_passages {n : ℕ} (P : Fin n × Fin n → Set V)
    (paths : ∀ i, PathSet G (P i))
    (apart : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (U : (Fin n × Fin n) × (Fin n × Fin n) → Set V)
    (disjoint : ∀ e f, e ≠ f → Disjoint (U e) (U f))
    (routes : ∀ i j, i ≠ j → ¬ Touch G (P i) (P j) →
      Passage G (Outside P) (Near G (P i)) (Near G (P j)) (U (i,j))) :
    Nonempty (Model G n) :=
  ⟨⟨branch G P U,connected_branch paths routes,disjoint_branch apart disjoint routes,
    fun i j edge => touch_branch paths routes i j edge.ne⟩⟩
end GNRS.Grid
