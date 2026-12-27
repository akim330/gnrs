import Proofs.Combinatorics.GNRSEarRoutes

/-!
# Lifting entire transactions across separations of order at most three

An expanded private reserve gains only vertices outside the kept
torso. Its rim contacts are unchanged. Pairwise disjointness of all
the expansions follows from the same four-attachment obstruction as
in the two paths theorem. In the opposite direction a connected set
projects to a connected set in the torso whenever a vertex survives.
-/

noncomputable section
namespace GNRS.Ear
open SimpleGraph Disc Set

variable {V : Type*} {G : SimpleGraph V} {S A K : Set V} {n k : ℕ} {f : Fin n → V}
  {M : Bend.Family n} {p : Bend.Chord n} {U : Bend.Chord n → Set V}

lemma Route.lift (r : Route (torso G (S \ K)) K f p A)
    (sub : K ⊆ S) (inside : ∀ i, f i ∈ K) :
    Route G S f p (expand G (S \ K) A) := by
  refine ⟨expand_sub (r.sub.trans sub) sdiff_subset,expand_connected r.conn,?_⟩
  intro i
  rw [← r.ends]
  constructor
  · rintro (h | ⟨_,_,_,_,_,_,s,_,h⟩)
    · exact h
    · exact ((s h).2 (inside i)).elim
  exact fun h => .inl h

lemma Routes.lift [Finite V] (r : Routes (torso G (S \ K)) K f M U)
    (sub : K ⊆ S) (inside : ∀ i, f i ∈ K) (small : Small G S K) :
    Routes G S f M (fun p => expand G (S \ K) (U p)) :=
  ⟨fun p hp => (r.route p hp).lift sub inside, fun p hp q hq ne =>
    small.separate (r.route p hp).sub (r.route q hq).sub (r.disjoint p hp q hq ne)⟩

lemma Crooked.lift [Finite V] (h : Crooked (torso G (S \ K)) K f k)
    (sub : K ⊆ S) (inside : ∀ i, f i ∈ K) (small : Small G S K) :
    Crooked G S f k := by
  obtain ⟨M,U,c,sz,r⟩ := h
  exact ⟨M,_,c,sz,r.lift sub inside small⟩

/-- The surviving vertices of a connected set remain connected in
the torso. A partition into reachable and unreachable vertices would
give an edge between the two parts by the first transition lemma. -/
lemma project (sub : A ⊆ S) (conn : (G.induce A).Connected) (meet : (A ∩ K).Nonempty) :
    ((torso G (S \ K)).induce (A ∩ K)).Connected := by
  let H := torso G (S \ K)
  obtain ⟨x,hx⟩ := meet
  let D := part H (A ∩ K) x
  apply Via.gather hx
  intro y hy
  by_contra off
  have cover : A ∩ K ⊆ D ∪ (K \ D) := by
    intro z hz
    by_cases k : z ∈ D
    · exact .inl k
    · exact .inr ⟨hz.2,k⟩
  have d : Disjoint D (K \ D) := Set.disjoint_sdiff_right
  obtain ⟨u,⟨_,du⟩,v,⟨av,kv,nv⟩,w⟩ := transition (X := D) (Y := K \ D) conn
    ⟨hx.1,mem_part H hx⟩ ⟨hy.1,hy.2,off⟩ d cover
  have uv : H.Adj u v := ⟨fun e => nv (e ▸ du),w.mono (sdiff_subset_sdiff_left sub)⟩
  exact nv (part_closed du ⟨av,kv⟩ uv)

#print axioms Route.lift
#print axioms Routes.lift
#print axioms Crooked.lift
#print axioms project
end GNRS.Ear
