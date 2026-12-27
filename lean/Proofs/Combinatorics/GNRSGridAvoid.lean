module

public import Proofs.Combinatorics.GNRSGridAvoidBound
public import Proofs.Combinatorics.GNRSGridMinimal
public import Proofs.Combinatorics.GNRSGridPassage

/-!
# Rerouting a bundle to avoid most columns

Keep only the edges inside the permitted set `W`, on the original
vertex type. Also restrict both terminal sets to `W` so that a
one-vertex path cannot be rerouted to an isolated vertex outside it.
Minimize the resulting graph while retaining the columns and the
linkage size. If too many columns meet many new paths, pigeonholing
their contact sets produces a tight array in this spanning subgraph.
-/

@[expose] public section

namespace GNRS.Grid
open SimpleGraph Finset
open scoped Classical
universe u
variable {V : Type u} {G H : SimpleGraph V} {W S T C : Set V} {a b : V} {t : ℕ}

/-- Transfer a given path without changing its list of vertices.
The edge set of the spanning restriction contains every used edge. -/
private lemma restrict_path {p : G.Walk a b} (path : p.IsPath)
    (sub : ∀ z ∈ p.support, z ∈ W) :
    ∃ q : (G.induce W).spanningCoe.Walk a b, q.IsPath ∧ q.support = p.support := by
  have edges : ∀ e ∈ p.edges, e ∈ (G.induce W).spanningCoe.edgeSet := by
    rintro ⟨x,y⟩ he
    have hx := sub x (p.fst_mem_support_of_mem_edges he)
    have hy := sub y (p.snd_mem_support_of_mem_edges he)
    change ((G.induce W).spanningCoe.induce W).Adj ⟨x,hx⟩ ⟨y,hy⟩
    rw [induce_spanningCoe,induce_adj]
    exact (G.mem_edgeSet).mp (p.edges_subset_edgeSet he)
  exact ⟨p.transfer _ edges,path.transfer edges,p.support_transfer edges⟩

/-- The columns are still paths in the spanning restriction. -/
private lemma restrict_column (p : PathSet G C) (sub : C ⊆ W) :
    PathSet (G.induce W).spanningCoe C := by
  obtain ⟨a,b,q,path,rfl⟩ := p
  obtain ⟨w,simple,eq⟩ := restrict_path path (W := W) (fun _ hz => sub hz)
  exact ⟨a,b,w,simple,by rw [eq]⟩

/-- The original bundle also survives, including its endpoints.
Use the equalities of supports to retain disjointness. -/
private lemma restrict_bundle (link : Bundle G W S T t) :
    Linkage (G.induce W).spanningCoe (S ∩ W) (T ∩ W) t := by
  obtain ⟨U,pass,apart⟩ := link
  have lift (i : Fin t) : ∃ a b, ∃ p : (G.induce W).spanningCoe.Walk a b,
      a ∈ S ∩ W ∧ b ∈ T ∩ W ∧ p.IsPath ∧ U i = {z | z ∈ p.support} := by
    obtain ⟨sub,a,ha,b,hb,w,path,eq⟩ := pass i
    rw [eq] at sub
    obtain ⟨p,simple,keep⟩ := restrict_path path (W := W) (fun _ hz => sub hz)
    exact ⟨a,b,p,⟨ha,sub w.start_mem_support⟩,⟨hb,sub w.end_mem_support⟩,simple,
      by rw [keep,eq]⟩
  choose a b p left right simple eq using lift
  refine ⟨a,b,p,fun i => ⟨left i,right i,simple i⟩,?_⟩
  intro i j ne z hi hj
  have dis := apart i j ne
  rw [eq i,eq j] at dis
  exact Set.disjoint_left.mp dis hi hj

/-- Walks in any further spanning subgraph stay inside `W` once
their starting points belong to it, including walks of length zero. -/
private lemma confined (le : H ≤ (G.induce W).spanningCoe) (w : H.Walk a b)
    (start : a ∈ W) : ∀ z ∈ w.support, z ∈ W := by
  induction w with
  | nil => simpa
  | @cons a x b e w ih =>
    have hx := (le e).mem_support_right
    rw [support_spanningCoe] at hx
    obtain ⟨x',_,rfl⟩ := hx
    intro z hz
    rw [Walk.support_cons,List.mem_cons] at hz
    exact hz.elim (fun eq => eq.symm ▸ start) (ih x'.property z)

/-- With no tight array in any spanning subgraph, one can reroute
the bundle in `W` so at most `bad d t` columns each meet at least
`r` of its paths. Endpoints stay in the prescribed terminal sets. -/
theorem avoid {V : Type u} [Fintype V] {G : SimpleGraph V} {W S T : Set V}
    {r d h t : ℕ} (men : Menger.{u}) (none : ∀ H ≤ G, ¬ TightArray H r d)
    (Q : Fin h → Set V) (paths : ∀ j, PathSet G (Q j))
    (apart : ∀ i j, i ≠ j → Disjoint (Q i) (Q j)) (sub : ∀ j, Q j ⊆ W)
    (link : Bundle G W S T t) :
    ∃ P : Fin t → Set V, (∀ i, Passage G W S T (P i)) ∧
      (∀ i j, i ≠ j → Disjoint (P i) (P j)) ∧
      (univ.filter fun j => r ≤ (univ.filter fun i => (P i ∩ Q j).Nonempty).card).card
        ≤ bad d t := by
  obtain ⟨H,le,cols,⟨a,b,p,ends,dis⟩,critical⟩ := minimal_linkage men
    (fun j => restrict_column (paths j) (sub j)) (restrict_bundle link)
  have host : H ≤ G := le.trans (G.spanningCoe_induce_le W)
  let P (i : Fin t) := {z | z ∈ (p i).support}
  refine ⟨P,?_,?_,?_⟩
  · intro i
    obtain ⟨⟨ha,start⟩,⟨hb,_⟩,path⟩ := ends i
    refine ⟨fun z hz => confined le (p i) start z hz,
      a i,ha,b i,hb,(p i).mapLe host,path.mapLe host,?_⟩
    rw [Walk.support_mapLe_eq_support]
  · exact fun i j ne => Set.disjoint_left.mpr (fun z => dis i j ne z)
  -- Test the original supports in H. The criticality witnesses
  -- refer to H and the restricted terminal sets.
  apply le_of_not_gt
  intro many
  obtain ⟨I,J,rows,columns,hits⟩ := many_contacts P Q many
  apply none H host
  refine ⟨S ∩ W,T ∩ W,t,h,a,b,p,Q,I,J,ends,dis,cols,apart,critical,rows,columns,?_⟩
  intro i hi j hj
  obtain ⟨z,hz,hq⟩ := hits i hi j hj
  exact ⟨z,hz,hq⟩
end GNRS.Grid
