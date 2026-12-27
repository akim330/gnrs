import Proofs.Combinatorics.GNRSRealSubdivision

/-!
# Splitting a prescribed subset of the edges

This is the combinatorial step before `eq:goal` in
`Papers/gnrs-article.tex` (§1 of `Research/GNRSChangingLengths.md`).
We use an auxiliary tight height only to obtain the underlying graph of
a subdivision. Put one new point on each edge specified by a predicate
on the uphill endpoints. The chart coordinate of a new point will have
no bearing on the lengths subsequently assigned to the two new edges.
-/

noncomputable section
namespace GNRS.Trace.Tight
open SimpleGraph

variable {V : Type*} {G : SimpleGraph V} (T : Tight G)
  (R : V → V → Prop) {v w : V}

/-- The chosen insertion point is strictly interior. -/
lemma half_inside (e : G.Adj v w) : T.len v w / 2 ∈ Set.Ioo 0 (T.len v w) :=
  ⟨half_pos (T.pos _ _ e), half_lt_self (T.pos _ _ e)⟩

/-- Each edge has just one uphill orientation. -/
def midPoint (e : G.Adj v w) (up : T.h v < T.h w) : T.Point :=
  .inside v w e up (T.len v w / 2) (T.half_inside e)

lemma edge_half (e : G.Adj v w) (up : T.h v < T.h w) :
    T.edge e up (T.len v w / 2) = T.midPoint e up :=
  T.edge_inside e up (T.half_inside e)

/-- The domain indexes exactly the new vertices. -/
abbrev inserted :=
  {p : V × V // G.Adj p.1 p.2 ∧ T.h p.1 < T.h p.2 ∧ R p.1 p.2}

variable [Fintype V]

/-- All old vertices and just the chosen interior points. -/
def cutMesh : Finset T.Point :=
  ((Set.finite_range (Point.vertex (T := T))).union
    (Set.finite_range (fun p : T.inserted R => T.midPoint p.property.1 p.property.2.1))).toFinset

lemma cut_mem (v : V) : T.network.pt v ∈ T.cutMesh R :=
  (Set.Finite.mem_toFinset _).mpr (.inl ⟨v, rfl⟩)

/-- The inclusion of the old vertices. -/
def cutVertex (v : V) : T.cutMesh R := ⟨.vertex v, T.cut_mem R v⟩

lemma cutVertex_injective : Function.Injective (T.cutVertex R) :=
  fun _ _ h => Point.vertex.inj (congrArg Subtype.val h)

/-- The vertex inserted on an edge satisfying the splitting predicate. -/
def cutMid (e : G.Adj v w) (up : T.h v < T.h w) (h : R v w) : T.cutMesh R :=
  ⟨T.midPoint e up, (Set.Finite.mem_toFinset _).mpr
    (.inr ⟨⟨(v,w), e, up, h⟩, rfl⟩)⟩

/-- An interior mark determines the edge and its exact chart coordinate.
In particular no other mark can interfere with the split. -/
lemma cut_interior (e : G.Adj v w) (up : T.h v < T.h w) {t : ℝ}
    (ht : t ∈ Set.Ioo 0 (T.len v w)) (h : T.edge e up t ∈ T.cutMesh R) :
    t = T.len v w / 2 ∧ R v w := by
  rw [T.edge_inside e up ht, cutMesh, Set.Finite.mem_toFinset] at h
  rcases h with ⟨u, he⟩ | ⟨⟨⟨x,y⟩, f, hu, hr⟩, he⟩
  · cases he
  · obtain ⟨hv, hw, hs⟩ := Point.inside.inj he
    change x = v at hv
    change y = w at hw
    subst x y
    exact ⟨hs.symm, hr⟩

/-- An unsplit edge survives as an edge of the subdivision. -/
lemma cut_whole (e : G.Adj v w) (up : T.h v < T.h w) (h : ¬R v w) :
    (T.subdivision (T.cutMesh R)).Adj (T.cutVertex R v) (T.cutVertex R w) := by
  refine .inl ⟨v, w, e, up, 0, T.len v w, le_rfl, T.pos _ _ e, le_rfl,
    T.edge_left e up le_rfl, T.edge_right e up le_rfl, ?_⟩
  exact fun _ ht hx => h (T.cut_interior R e up ht hx).2

/-- A split edge gives two genuine consecutive edges. -/
lemma cut_halves (e : G.Adj v w) (up : T.h v < T.h w) (h : R v w) :
    (T.subdivision (T.cutMesh R)).Adj (T.cutVertex R v) (T.cutMid R e up h) ∧
      (T.subdivision (T.cutMesh R)).Adj (T.cutMid R e up h) (T.cutVertex R w) := by
  obtain ⟨hl, hr⟩ := T.half_inside e
  constructor
  · refine .inl ⟨v, w, e, up, 0, T.len v w / 2, le_rfl, hl, hr.le,
      T.edge_left e up le_rfl, T.edge_half e up, ?_⟩
    intro t ht hx
    exact ht.2.ne (T.cut_interior R e up ⟨ht.1, ht.2.trans hr⟩ hx).1
  · refine .inl ⟨v, w, e, up, T.len v w / 2, T.len v w, hl.le, hr, le_rfl,
      T.edge_half e up, T.edge_right e up le_rfl, ?_⟩
    intro t ht hx
    exact ht.1.ne' (T.cut_interior R e up ⟨hl.trans ht.1, ht.2⟩ hx).1

/-- A property of ordered edges can be verified just on the old unsplit
edges and on the two halves of the split ones. This rules out spurious
shortcuts through any other pairs of marks. -/
lemma cut_gap {P : T.cutMesh R → T.cutMesh R → Prop}
    (whole : ∀ v w, G.Adj v w → T.h v < T.h w → ¬R v w →
      P (T.cutVertex R v) (T.cutVertex R w))
    (halves : ∀ v w (e : G.Adj v w) (up : T.h v < T.h w) (h : R v w),
      P (T.cutVertex R v) (T.cutMid R e up h) ∧
      P (T.cutMid R e up h) (T.cutVertex R w))
    {x y : T.cutMesh R} (g : T.Gap (T.cutMesh R) x y) : P x y := by
  obtain ⟨v, w, e, up, s, t, hs, hst, ht, hx, hy, free⟩ := g
  have hx' : T.edge e up s ∈ T.cutMesh R := hx.symm ▸ x.property
  have hy' : T.edge e up t ∈ T.cutMesh R := hy.symm ▸ y.property
  rcases hs.eq_or_lt with h0 | h0
  · subst s
    have xeq : x = T.cutVertex R v := Subtype.ext (hx.symm.trans (T.edge_left e up le_rfl))
    rw [xeq]
    rcases ht.eq_or_lt with h1 | h1
    · subst t
      have yeq : y = T.cutVertex R w := Subtype.ext (hy.symm.trans (T.edge_right e up le_rfl))
      rw [yeq]
      apply whole v w e up
      intro h
      apply free _ (T.half_inside e)
      rw [T.edge_half e up]
      exact (T.cutMid R e up h).property
    · obtain ⟨he, h⟩ := T.cut_interior R e up ⟨hst, h1⟩ hy'
      subst t
      have yeq : y = T.cutMid R e up h := Subtype.ext (hy.symm.trans (T.edge_half e up))
      rw [yeq]
      exact (halves v w e up h).1
  · obtain ⟨he, h⟩ := T.cut_interior R e up ⟨h0, hst.trans_le ht⟩ hx'
    subst s
    have xeq : x = T.cutMid R e up h := Subtype.ext (hx.symm.trans (T.edge_half e up))
    rcases ht.eq_or_lt with h1 | h1
    · subst t
      have yeq : y = T.cutVertex R w := Subtype.ext (hy.symm.trans (T.edge_right e up le_rfl))
      rw [xeq, yeq]
      exact (halves v w e up h).2
    · exact (hst.ne' (T.cut_interior R e up ⟨h0.trans hst, h1⟩ hy').1).elim

#print axioms half_inside
#print axioms edge_half
#print axioms cut_mem
#print axioms cutVertex_injective
#print axioms cut_interior
#print axioms cut_whole
#print axioms cut_halves
#print axioms cut_gap

end GNRS.Trace.Tight
