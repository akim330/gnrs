import Proofs.Combinatorics.GNRSColumnRobust

/-!
# Finding edges for the two connectivity inductions

If deleting the endpoints of an edge can leave a cut vertex, choose
such a triple with a separated side of minimum size. The cut vertex
touches that side. Its edge to a vertex of the side works, since a
second bad triple would separate a strictly smaller side. The first
edge keeps its surviving endpoints together in this second cut.

The analogous two-connected argument can keep one endpoint fixed.
We use it to preserve all designated vertices while constructing
rooted minor models.
-/

noncomputable section
namespace GNRS.Column
open SimpleGraph Set

variable {V : Type*} {G : SimpleGraph V} {S A B U T : Set V} {x y d : V}

/-- Intersect two separated sides. Restoring d gives a neighbor in B
which must still be in A. No vertex of the old separator U lies in B,
so closing the intersection inside the second cut cannot leave A. -/
lemma CutSide.shrink (ha : CutSide G (S \ insert x U) A) (hd : d ∈ A)
    (hb : CutSide G (S \ insert d T) B) (hx : x ∈ T)
    (conn : (G.induce (S \ T)).Preconnected) (avoid : Disjoint B U) :
    CutSide G (S \ insert d T) (A ∩ B) ∧ A ∩ B ⊂ A := by
  have old {v} (hv : v ∈ B) : v ∈ S \ insert x U := by
    obtain ⟨hs,ne⟩ := hb.sub hv
    refine ⟨hs, fun h => ?_⟩
    rcases mem_insert_iff.mp h with rfl | hU
    · exact ne (mem_insert_of_mem _ hx)
    · exact Set.disjoint_left.mp avoid hv hU
  obtain ⟨w, hw, nw⟩ := hb.outside
  obtain ⟨z,hz,e⟩ := hb.touches conn
  refine ⟨⟨inter_subset_right.trans hb.sub, ⟨z, ha.closed hd (old hz) e, hz⟩,
    ⟨w,hw,fun h => nw h.2⟩, ?_⟩, inter_subset_left, ?_⟩
  · intro v t hv ht edge
    have h := hb.closed hv.2 ht edge
    exact ⟨ha.closed hv.1 (old h) edge, h⟩
  · exact fun h => (hb.sub (h hd).2).2 (mem_insert _ _)

/-- The two endpoints of an edge cannot belong to different sides.
If at least one remains, choose a cut side avoiding both. -/
lemma cut_away_edge (bad : ¬ (G.induce T).Preconnected)
    (e : G.Adj x y) (remains : x ∈ T ∨ y ∈ T) :
    ∃ B, CutSide G T B ∧ Disjoint B {x,y} := by
  have pick {a b : V} (h : a ∈ T) (f : G.Adj a b) :
      ∃ B, CutSide G T B ∧ a ∉ B ∧ b ∉ B := by
    obtain ⟨B,c,n⟩ := cut_avoiding bad h
    exact ⟨B,c,n,fun hb => n (c.closed hb h f.symm)⟩
  rcases remains with h|h
  · obtain ⟨B,c,n,m⟩ := pick h e
    exact ⟨B,c,by simp [Set.disjoint_left]; grind⟩
  · obtain ⟨B,c,n,m⟩ := pick h e.symm
    exact ⟨B,c,by simp [Set.disjoint_left]; grind⟩

variable [Fintype V]

/-- At least two vertices in S give a neighbor of any specified vertex. -/
lemma neighbor_on (conn : (G.induce S).Preconnected) (size : 2 ≤ S.ncard) (hx : x ∈ S) :
    ∃ y ∈ S, G.Adj x y := by
  have out : (S \ {x}).Nonempty := by
    by_contra h
    have sub : S ⊆ {x} := fun z hz => by_contra fun ne => h ⟨z,hz,ne⟩
    have b := ncard_le_ncard sub
    rw [ncard_singleton] at b
    omega
  obtain ⟨_,rfl,y,hy,e⟩ := edge_exits conn (singleton_subset_iff.mpr hx) (singleton_nonempty x) out
  exact ⟨y,hy.1,e⟩

/-- Failure after deleting adjacent x,y is witnessed by a single
additional vertex of S, distinct from both. -/
lemma third_vertex (three : Robust G S 3) (bad : ¬ Robust G (S \ {x,y}) 2) :
    ∃ z ∈ S \ {x,y}, ¬ (G.induce (S \ insert z {x,y})).Preconnected := by
  have h := three {x,y} (by have := ncard_insert_le x {y}; simp at this; omega)
  unfold Robust at bad
  push Not at bad
  obtain ⟨T,size,disc⟩ := bad
  rcases (ncard_le_one_iff_eq (s := T)).mp (show T.ncard ≤ 1 by omega) with rfl | ⟨z,rfl⟩
  · rw [show (S \ {x,y}) \ ∅ = S \ {x,y} by ext; simp] at disc
    exact (disc h).elim
  have hz : z ∈ S \ {x,y} := by
    by_contra no
    rw [show (S \ {x,y}) \ {z} = S \ {x,y} by ext; simp; grind] at disc
    exact disc h
  exact ⟨z, hz, by rw [show S \ insert z {x,y} = (S \ {x,y}) \ {z} by ext; simp; tauto]; exact disc⟩

omit [Fintype V] in
lemma cut_exists (bad : ¬ (G.induce S).Preconnected) : ∃ A, CutSide G S A := by
  have nonempty : S.Nonempty := by
    by_contra h
    exact bad fun u _ => (h ⟨u.val, u.property⟩).elim
  obtain ⟨A,ha,_⟩ := cut_avoiding bad nonempty.choose_spec
  exact ⟨A,ha⟩

omit [Fintype V] in
lemma Robust.delete_pair (three : Robust G S 3) (x y : V) :
    (G.induce (S \ {x,y})).Preconnected :=
  three {x,y} (by have := ncard_insert_le x {y}; simp at this; omega)

/-- The contractible edge lemma for finite three-connected graphs. -/
theorem contractible_edge (G : SimpleGraph V) (S : Set V)
    (size : 4 ≤ S.ncard) (three : Robust G S 3) :
    ∃ x ∈ S, ∃ y ∈ S, G.Adj x y ∧ Robust G (S \ {x,y}) 2 := by
  classical
  by_contra! fail
  let family : Set (Set V) := {A | ∃ u ∈ S, ∃ v ∈ S, G.Adj u v ∧
    ∃ w ∈ S \ {u,v}, CutSide G (S \ insert w {u,v}) A}
  have someSide : family.Nonempty := by
    obtain ⟨u,hu⟩ := (ncard_pos (s := S)).mp (by omega)
    obtain ⟨v,hv,e⟩ := neighbor_on (three.preconnected (by decide)) (by omega) hu
    obtain ⟨w,hw,bad⟩ := third_vertex three (fail u hu v hv e)
    obtain ⟨A,ha⟩ := cut_exists bad
    exact ⟨A,u,hu,v,hv,e,w,hw,ha⟩
  obtain ⟨A,⟨u,hu,v,hv,e,w,hw,ha⟩,smallest⟩ :=
    Set.exists_min_image family Set.ncard (toFinite _) someSide
  -- Attach the essential third vertex w to the minimal side.
  obtain ⟨d,hd,wd⟩ := ha.touches (three.delete_pair u v)
  have ds := ha.sub hd
  obtain ⟨z,hz,bad⟩ := third_vertex three (fail w hw.1 d ds.1 wd)
  rw [show S \ insert z {w,d} = S \ insert d {w,z} by ext; simp; tauto] at bad
  -- At least one of u,v survives because they are distinct and only
  -- the extra vertex z can remove one of them.
  have remains : u ∈ S \ insert d {w,z} ∨ v ∈ S \ insert d {w,z} := by
    have ne := e.ne
    simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff] at ds hw ⊢
    grind
  obtain ⟨B,hb,away⟩ := cut_away_edge bad e remains
  obtain ⟨cut,lt⟩ := ha.shrink hd hb (mem_insert _ _) (three.delete_pair w z) away
  have mem : A ∩ B ∈ family := by
    refine ⟨w,hw.1,d,ds.1,wd,z,hz,?_⟩
    rw [show S \ insert z {w,d} = S \ insert d {w,z} by ext; simp; tauto]
    exact cut
  exact (ncard_lt_ncard lt).not_ge (smallest _ mem)

/-- A two-connected graph allows a contraction at any prescribed
vertex. After the contraction, deleting the merged vertex leaves the
graph in this conclusion. -/
theorem contractible_at (two : Robust G S 2) (size : 2 ≤ S.ncard) (hx : x ∈ S) :
    ∃ y ∈ S, G.Adj x y ∧ (G.induce (S \ {x,y})).Preconnected := by
  classical
  by_contra! fail
  let family : Set (Set V) := {A | ∃ f ∈ S, G.Adj x f ∧ CutSide G (S \ {x,f}) A}
  have someSide : family.Nonempty := by
    obtain ⟨f,hf,e⟩ := neighbor_on (two.preconnected (by decide)) size hx
    obtain ⟨A,ha⟩ := cut_exists (fail f hf e)
    exact ⟨A,f,hf,e,ha⟩
  obtain ⟨A,⟨f,hf,e,ha⟩,smallest⟩ :=
    Set.exists_min_image family Set.ncard (toFinite _) someSide
  obtain ⟨d,hd,xd⟩ := ha.touches (two {f} (by simp))
  have ds := ha.sub hd
  have bad := fail d ds.1 xd
  rw [show S \ {x,d} = S \ {d,x} by ext; simp; tauto] at bad
  have rem : f ∈ S \ {d,x} := by
    have ne := e.ne
    simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff] at ds ⊢
    grind
  obtain ⟨B,hb,away⟩ := cut_avoiding bad rem
  obtain ⟨cut,lt⟩ := ha.shrink hd hb (mem_singleton _) (two {x} (by simp))
    (by simpa using away)
  have mem : A ∩ B ∈ family := by
    refine ⟨d,ds.1,xd,?_⟩
    rw [show S \ {x,d} = S \ {d,x} by ext; simp; tauto]
    exact cut
  exact (ncard_lt_ncard lt).not_ge (smallest _ mem)

#print axioms CutSide.shrink
#print axioms cut_away_edge
#print axioms neighbor_on
#print axioms third_vertex
#print axioms cut_exists
#print axioms Robust.delete_pair
#print axioms contractible_edge
#print axioms contractible_at
end GNRS.Column
