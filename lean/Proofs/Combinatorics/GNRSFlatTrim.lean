module

public import Proofs.Combinatorics.GNRSFlatMesh
public import Proofs.Combinatorics.GNRSGridTarget
public import Proofs.Combinatorics.GNRSDiscLine

/-!
# Trimming a square minor

For every forward grid step fix one actual edge between its two
branches. In each branch join the selected endpoints of its incident
edges to a common vertex by simple paths. This keeps the grid and
makes the four-path bound in Mesh.cover independent of the branch
size and the degrees in the host graph.
-/

@[expose] public section

namespace GNRS.Flat.Mesh
open SimpleGraph Disc

variable {V : Type*} {G : SimpleGraph V} {n : ℕ}

/-- Within one connected branch retain four specified vertices.
The cover paths can share their start. -/
private theorem prune {B : Set V} (c : (G.induce B).Connected)
    (pin : Fin 4 → V) (inside : ∀ i, pin i ∈ B) :
    ∃ C ⊆ B, (G.induce C).Connected ∧ (∀ i, pin i ∈ C) ∧
      ∃ L : Fin 4 → List V,
        (∀ i, (L i).IsChain G.Adj ∧ (L i).Nodup ∧ nodes (L i) ⊆ C) ∧
        ∀ z ∈ C, ∃ i, z ∈ L i := by
  choose L line sub using fun i =>
    (Via.along c (Set.Subset.refl _) (inside 0) (inside i)).line
  let C := ⋃ i, nodes (L i)
  have inC (i) : nodes (L i) ⊆ C := Set.subset_iUnion (fun j => nodes (L j)) i
  have keep (i) : pin i ∈ C := inC i (line i).finish
  refine ⟨C,Set.iUnion_subset sub,?_,keep,L,
    fun i => ⟨(line i).chain,(line i).nd,inC i⟩,fun _ h => Set.mem_iUnion.mp h⟩
  apply Via.gather (keep 0)
  intro y hy
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hy
  exact Via.along (line i).conn (inC i) (line i).start hi

private def next (x : Fin n) : Fin n := ⟨min (x.val+1) (n-1),by omega⟩
private def prev (x : Fin n) : Fin n := ⟨x.val-1,by omega⟩

/-- Stay in each original branch. This keeps a record of the old
coordinates when the final cylinder is tested against separators. -/
def Refines (M : Mesh G n n) (N : Grid.Model G n) :=
  ∀ x y : Fin n, M.cell x.val y.val ⊆ N.branch (x,y)

/-- Trimming works even when there are no branches. -/
theorem trim (N : Grid.Model G n) : ∃ M : Mesh G n n, M.Refines N := by
  have pick (z t) : ∃ x ∈ N.branch z, ∃ y ∈ N.branch t,
      (Grid.square n).Adj z t → G.Adj x y := by
    by_cases h : (Grid.square n).Adj z t
    · obtain ⟨x,hx,y,hy,e⟩ := N.edge _ _ h
      exact ⟨x,hx,y,hy,fun _ => e⟩
    obtain ⟨x,hx⟩ := Disc.inhabited (N.connected z)
    obtain ⟨y,hy⟩ := Disc.inhabited (N.connected t)
    exact ⟨x,hx,y,hy,fun e => (h e).elim⟩
  choose out hout inn hinn edge using pick
  let pin (z : Fin n × Fin n) (i : Fin 4) :=
    if i.val = 0 then out z (next z.1,z.2)
    else if i.val = 1 then out z (z.1,next z.2)
    else if i.val = 2 then inn (prev z.1,z.2) z
    else inn (z.1,prev z.2) z
  have inside (z i) : pin z i ∈ N.branch z := by
    unfold pin
    split_ifs <;> first | exact hout _ _ | exact hinn _ _
  choose C sub conn keep cover using fun z => prune (N.connected z) (pin z) (inside z)
  let cell (x y : ℕ) := if hx : x < n then
      if hy : y < n then C (⟨x,hx⟩,⟨y,hy⟩) else ∅ else ∅
  have val {x y : ℕ} (hx : x < n) (hy : y < n) :
      cell x y = C (⟨x,hx⟩,⟨y,hy⟩) := by simp only [cell,dite_eq_left hx,dite_eq_left hy]
  have across (x y u : Fin n) (inc : x.val+1 = u.val) :
      Touch G (C (x,y)) (C (u,y)) := by
    have e : next x = u := Fin.ext (by dsimp only [next]; omega)
    have d : prev u = x := Fin.ext (by dsimp only [prev]; omega)
    have a : out (x,y) (next x,y) ∈ C (x,y) := keep (x,y) 0
    have b : inn (prev u,y) (u,y) ∈ C (u,y) := keep (u,y) 2
    rw [e] at a
    rw [d] at b
    refine ⟨_,a,_,b,edge _ _ ?_⟩
    exact boxProd_adj_left.mpr (by rw [pathGraph_adj]; omega)
  have down (x y v : Fin n) (inc : y.val+1 = v.val) :
      Touch G (C (x,y)) (C (x,v)) := by
    have e : next y = v := Fin.ext (by dsimp only [next]; omega)
    have d : prev v = y := Fin.ext (by dsimp only [prev]; omega)
    have a : out (x,y) (x,next y) ∈ C (x,y) := keep (x,y) 1
    have b : inn (x,prev v) (x,v) ∈ C (x,v) := keep (x,v) 3
    rw [e] at a
    rw [d] at b
    refine ⟨_,a,_,b,edge _ _ ?_⟩
    exact boxProd_adj_right.mpr (by rw [pathGraph_adj]; omega)
  refine ⟨⟨cell,?_,?_,?_,?_,?_⟩,?_⟩
  · intro x y hx hy
    rw [val hx hy]
    exact conn _
  · intro x y u v hx hy hu hv ne
    rw [val hx hy,val hu hv]
    apply (N.disjoint _ _ _).mono (sub _) (sub _)
    simp only [ne_eq,Prod.mk.injEq,Fin.ext_iff]
    omega
  · intro x y hx hy
    rw [val (show x < n by omega) hy,val hx hy]
    exact across _ _ _ rfl
  · intro x y hx hy
    rw [val hx (show y < n by omega),val hx hy]
    exact down _ _ _ rfl
  · intro x y hx hy
    rw [val hx hy]
    exact cover _
  intro x y
  change cell x.val y.val ⊆ N.branch _
  rw [val x.isLt y.isLt]
  exact sub _

end GNRS.Flat.Mesh
