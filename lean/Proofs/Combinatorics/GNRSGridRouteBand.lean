import Proofs.Combinatorics.GNRSGridRouteTuple
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

/-!
# Vertical routes inside a single column of a path array

Following Lemma 8 of Diestel, Gorbunov, Jensen and Thomassen, introduce
an auxiliary graph on the rows. Its edges are witnessed by connected
pieces of the column avoiding every third row. A walk in the auxiliary
graph can be realized in the host because all the contacts with a
given row are contained in a connected segment reserved for this
column. When realizing one edge of the grid, stop just before entering
the destination segment so the resulting branch sets are disjoint.
-/

noncomputable section
namespace GNRS.Grid.Route
open SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {n r : ℕ} {S T : Set V}

/-- An actual edge from one set to another. -/
def Touch (G : SimpleGraph V) (S T : Set V) : Prop :=
  ∃ x ∈ S, ∃ y ∈ T, G.Adj x y

lemma Touch.symm (h : Touch G S T) : Touch G T S := by
  obtain ⟨x,hx,y,hy,e⟩ := h
  exact ⟨y,hy,x,hx,e.symm⟩

lemma Touch.mono {S' T' : Set V} (h : Touch G S T) (a : S ⊆ S') (b : T ⊆ T') :
    Touch G S' T' := by
  obtain ⟨x,hx,y,hy,e⟩ := h
  exact ⟨x,a hx,y,b hy,e⟩

private lemma point (G : SimpleGraph V) (x : V) : (G.induce {x}).Connected := by
  refine (connected_iff_exists_forall_reachable _).mpr ⟨⟨x,rfl⟩,?_⟩
  rintro ⟨y,hy⟩
  change y = x at hy
  subst y
  exact .rfl

/-- While scanning a walk backwards from a fixed end, grow the
connected part that avoids the target until the first entry edge. -/
private lemma stop {C : Set V} {x y : C} (p : (G.induce C).Walk x y)
    (end_out : y.val ∉ T) :
    ∃ D ⊆ C, (G.induce D).Connected ∧ y.val ∈ D ∧ Disjoint D T ∧
      (x.val ∈ D ∨ Touch G D T) := by
  induction p with
  | @nil y =>
    exact ⟨{_},Set.singleton_subset_iff.mpr y.property,point G _,rfl,
      Set.disjoint_singleton_left.mpr end_out,.inl rfl⟩
  | @cons x z _ e _ ih =>
    obtain ⟨D,sub,con,mem,dis,h⟩ := ih end_out
    rcases h with hz | done
    · have a : G.Adj z.val x.val := e.symm
      by_cases tx : x.val ∈ T
      · exact ⟨D,sub,con,mem,dis,.inr ⟨_,hz,_,tx,a⟩⟩
      exact ⟨D ∪ {x.val},Set.union_subset sub (Set.singleton_subset_iff.mpr x.property),
        connected_induce_union con.preconnected (point G _).preconnected hz rfl a,
        .inl mem,Set.disjoint_union_left.mpr ⟨dis,Set.disjoint_singleton_left.mpr tx⟩,
        .inl (.inr rfl)⟩
    · exact ⟨D,sub,con,mem,dis,.inr done⟩

/-- Clip the last contact. Adjoining the entire source segment keeps
the clipped branch connected and still avoids the target. -/
private lemma clip {C : Set V} (con : (G.induce C).Connected)
    (a : S ⊆ C) (b : T ⊆ C) (sc : (G.induce S).Connected) (tc : (G.induce T).Connected)
    (st : Disjoint S T) :
    ∃ D ⊆ C, (G.induce D).Connected ∧ S ⊆ D ∧ Disjoint D T ∧ Touch G D T := by
  obtain ⟨y,hy⟩ := sc.nonempty
  obtain ⟨x,hx⟩ := tc.nonempty
  obtain ⟨p⟩ := con ⟨x,b hx⟩ ⟨y,a hy⟩
  obtain ⟨D,sub,c,mem,dis,h⟩ := stop p (Set.disjoint_left.mp st hy)
  refine ⟨S ∪ D, Set.union_subset a sub,
    induce_union_connected sc.preconnected c.preconnected ⟨y,hy,mem⟩, Set.subset_union_left,
    Set.disjoint_union_left.mpr ⟨st,dis⟩, ?_⟩
  exact (h.resolve_left (fun h' => Set.disjoint_left.mp dis h' hx)).mono
    Set.subset_union_right (Set.Subset.refl _)

/-- The connected segments at one column and the column itself. -/
structure Band (G : SimpleGraph V) (r : ℕ) where
  row : Fin r → Set V
  col : Set V
  conn : ∀ i, (G.induce (row i)).Connected
  apart : ∀ i j, i ≠ j → Disjoint (row i) (row j)
  cross : (G.induce col).Connected
  meets : ∀ i, (row i ∩ col).Nonempty

namespace Band
variable (B : Band G r)

/-- The region reserved for this column includes all its row segments. -/
def region := {v | v ∈ B.col ∨ ∃ i, v ∈ B.row i}

/-- Consecutive visits to distinct rows can be used as edges between
them, regardless of the number of visits to either row. -/
def graph : SimpleGraph (Fin r) where
  Adj i j := i ≠ j ∧ ∃ C ⊆ B.col, (G.induce C).Connected ∧
    (B.row i ∩ C).Nonempty ∧ (B.row j ∩ C).Nonempty ∧
    ∀ k, (B.row k ∩ C).Nonempty → k = i ∨ k = j
  symm := by
    constructor
    rintro i j ⟨ne,C,sub,c,a,b,f⟩
    exact ⟨ne.symm,C,sub,c,b,a,fun k h => (f k h).symm⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Along a walk of the column keep its most recently visited row
and the connected tail since that visit. -/
private lemma scan {i : Fin r} {x y : B.col} (p : (G.induce B.col).Walk x y)
    (hy : y.val ∈ B.row i) :
    ∃ j, B.graph.Reachable i j ∧ ∃ C ⊆ B.col, (G.induce C).Connected ∧
      x.val ∈ C ∧ (B.row j ∩ C).Nonempty ∧ ∀ k, (B.row k ∩ C).Nonempty → k = j := by
  have reset (v : B.col) (j : Fin r) (hv : v.val ∈ B.row j) :
      ∀ k, (B.row k ∩ {v.val}).Nonempty → k = j := by
    rintro k ⟨z,hz,h⟩
    rw [show z = v.val from h] at hz
    exact Classical.byContradiction fun ne => Set.disjoint_left.mp (B.apart _ _ ne) hz hv
  induction p with
  | @nil y =>
    exact ⟨i,.rfl,{y.val},Set.singleton_subset_iff.mpr y.property,point G _,rfl,
      ⟨_,hy,rfl⟩,reset y i hy⟩
  | @cons x z _ e _ ih =>
    obtain ⟨j,path,C,sub,c,hz,hit,one⟩ := ih hy
    let D := C ∪ {x.val}
    have sub' : D ⊆ B.col := Set.union_subset sub (Set.singleton_subset_iff.mpr x.property)
    have c' : (G.induce D).Connected :=
      connected_induce_union c.preconnected (point G _).preconnected hz rfl
        (show G.Adj z.val x.val from e.symm)
    have hit' : (B.row j ∩ D).Nonempty :=
      hit.mono (Set.inter_subset_inter_right _ Set.subset_union_left)
    have two (k) : (B.row k ∩ D).Nonempty → k = j ∨ x.val ∈ B.row k := by
      rintro ⟨v,hv,mem | mem⟩
      · exact .inl (one k ⟨_,hv,mem⟩)
      · exact .inr ((show v = x.val from mem) ▸ hv)
    by_cases new : ∃ k, x.val ∈ B.row k
    · obtain ⟨k,hk⟩ := new
      refine ⟨k,?_,{x.val},Set.singleton_subset_iff.mpr x.property,point G _,rfl,
        ⟨_,hk,rfl⟩,reset x k hk⟩
      by_cases eq : j = k
      · exact eq ▸ path
      have edge : B.graph.Adj j k :=
        ⟨eq,D,sub',c',hit',⟨_,hk,.inr rfl⟩,
          fun l hl => (two l hl).imp_right fun a => reset x k hk l ⟨_,a,rfl⟩⟩
      exact path.trans edge.reachable
    · exact ⟨j,path,D,sub',c',.inr rfl,hit',
        fun k h => (two k h).resolve_right fun a => new ⟨k,a⟩⟩

theorem connected (hr : 0 < r) : B.graph.Connected := by
  refine (connected_iff_exists_forall_reachable _).mpr ⟨⟨0,hr⟩,?_⟩
  intro j
  obtain ⟨y,hy,cy⟩ := B.meets ⟨0,hr⟩
  obtain ⟨x,hx,cx⟩ := B.meets j
  obtain ⟨p⟩ := B.cross ⟨x,cx⟩ ⟨y,cy⟩
  obtain ⟨k,path,C,_,_,a,_,one⟩ := B.scan p hy
  rwa [one j ⟨x,hx,a⟩]

/-- The detours needed to lift a walk in the auxiliary graph only
use the segments whose indices occur on that walk. -/
private theorem lift {i j : Fin r} (p : B.graph.Walk i j) :
    ∃ C ⊆ B.region, (G.induce C).Connected ∧ B.row i ⊆ C ∧ B.row j ⊆ C ∧
      ∀ k, (B.row k ∩ C).Nonempty → k ∈ p.support := by
  have unique (i k) (h : (B.row k ∩ B.row i).Nonempty) : k = i := by
    obtain ⟨x,a,b⟩ := h
    exact Classical.byContradiction fun ne => Set.disjoint_left.mp (B.apart _ _ ne) a b
  induction p with
  | nil =>
    refine ⟨_,fun _ a => .inr ⟨_,a⟩,B.conn _,Set.Subset.refl _,Set.Subset.refl _,?_⟩
    intro k hk
    exact List.mem_singleton.mpr (unique _ _ hk)
  | @cons i j k e p ih =>
    obtain ⟨C,sub,c,a,b,one⟩ := ih
    obtain ⟨_,D,sub',c',⟨x,rx,dx⟩,⟨y,ry,dy⟩,two⟩ := e
    have join := induce_union_connected (B.conn i).preconnected c'.preconnected ⟨x,rx,dx⟩
    have join' := induce_union_connected join.preconnected c.preconnected ⟨y,.inr dy,a ry⟩
    refine ⟨(B.row i ∪ D) ∪ C,?_,join',fun _ h => .inl (.inl h),fun _ h => .inr (b h),?_⟩
    · exact Set.union_subset (Set.union_subset (fun _ h => .inr ⟨i,h⟩)
        (fun _ h => .inl (sub' h))) sub
    · rintro l ⟨z,hz,(hz' | hz') | hz'⟩
      · exact List.mem_cons.mpr (.inl (unique _ _ ⟨_,hz,hz'⟩))
      · exact List.mem_cons.mpr ((two l ⟨_,hz,hz'⟩).imp_right fun (eq : l = j) =>
          eq.symm ▸ p.start_mem_support)
      · exact List.mem_cons.mpr (.inr (one l ⟨_,hz,hz'⟩))

/-- Realize one outgoing vertical grid edge. The resulting set
contains its own row segment and misses every other chosen row. -/
theorem route {f : Fin n → Fin r} (good : Good B.graph f)
    (i j : Fin n) (ij : i.val + 1 = j.val) :
    ∃ D ⊆ B.region, (G.induce D).Connected ∧ B.row (f i) ⊆ D ∧
      (∀ k, k ≠ i → Disjoint (B.row (f k)) D) ∧ Touch G D (B.row (f j)) := by
  obtain ⟨p,hp⟩ := good.join i j ij
  obtain ⟨C,sub,c,a,b,one⟩ := B.lift p
  obtain ⟨D,sub',c',a',dis,touch⟩ := clip c a b (B.conn _) (B.conn _)
    (B.apart _ _ (good.inj.ne (by omega)))
  refine ⟨D,sub'.trans sub,c',a',?_,touch⟩
  intro k ne
  apply Set.disjoint_left.mpr
  intro v hv mem
  have h := (hp k (one _ ⟨v,hv,sub' mem⟩)).resolve_left ne
  exact Set.disjoint_left.mp dis mem (h ▸ hv)

#print axioms Touch
#print axioms Touch.symm
#print axioms Touch.mono
#print axioms point
#print axioms stop
#print axioms clip
#print axioms Band
#print axioms graph
#print axioms scan
#print axioms connected
#print axioms lift
#print axioms route

end Band
end GNRS.Grid.Route
