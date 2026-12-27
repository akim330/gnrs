import Proofs.Combinatorics.GNRSDiscPath

/-!
# Compression at a boundary with no cross

Keep a minimum set of vertices containing the boundary such that every
connected off-set piece sees at most three kept vertices. Complete each
attachment to a clique in the torso. Minimality directly gives robustness,
without choosing a sequence of elementary reductions. The next file lifts
two disjoint connections from this torso to the original graph.
-/

noncomputable section
namespace GNRS.Disc
open SimpleGraph Set

variable {V : Type*} {G : SimpleGraph V} {D R S U A : Set V} {x y : V}

/-- A possible internal portion of a path: connected and adjacent to
both endpoints. The endpoints themselves are not required to lie in A. -/
structure Body (G : SimpleGraph V) (x y : V) (A : Set V) : Prop where
  conn : (G.induce A).Connected
  left : ∃ u ∈ A, G.Adj x u
  right : ∃ v ∈ A, G.Adj y v

lemma Body.symm (h : Body G x y A) : Body G y x A :=
  ⟨h.conn, h.right, h.left⟩

/-- A nontrivial connection with interiors in U. -/
def Link (G : SimpleGraph V) (U : Set V) (x y : V) : Prop :=
  G.Adj x y ∨ ∃ A ⊆ U, Body G x y A

lemma Link.symm (h : Link G U x y) : Link G U y x := by
  rcases h with e | ⟨A, s, b⟩
  · exact .inl e.symm
  · exact .inr ⟨A, s, b.symm⟩

lemma Link.mono (h : Link G U x y) (s : U ⊆ S) : Link G S x y := by
  rcases h with e | ⟨A, a, b⟩
  · exact .inl e
  · exact .inr ⟨A, a.trans s, b⟩

/-- Edges after removing U and completing its attachments. We will
only use the induced graph on the remaining vertices. -/
def torso (G : SimpleGraph V) (U : Set V) : SimpleGraph V where
  Adj x y := x ≠ y ∧ Link G U x y
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma torso_edge (U : Set V) (e : G.Adj x y) : (torso G U).Adj x y :=
  ⟨e.ne, .inl e⟩

/-- Every connected piece outside S but still in D sees at most
three vertices of S. -/
def Small (G : SimpleGraph V) (D S : Set V) : Prop :=
  ∀ A ⊆ D \ S, (G.induce A).Connected → (ports G S A).ncard ≤ 3

/-- A component avoiding S in a connected region that meets S has
an edge to S. -/
lemma part_exit (c : (G.induce A).Connected) (hx : x ∈ A \ S)
    (meet : (A ∩ S).Nonempty) :
    ∃ u ∈ part G (A \ S) x, ∃ v ∈ A ∩ S, G.Adj u v := by
  obtain ⟨y, hy, sy⟩ := meet
  by_contra! h
  have k : y ∈ part G (A \ S) x := by
    apply propagate c hx.1 (mem_part G hx) _ hy
    intro u _ v hv e hu
    exact part_closed hu ⟨hv, fun sv => h u hu v ⟨hv,sv⟩ e⟩ e
  exact (part_sub G _ _ k).2 sy

/-- If a discarded piece also contains an old kept vertex, all its
new attachments were torso-neighbors of the discarded kept set. -/
lemma ports_after (h : A ⊆ D \ (S \ U)) (c : (G.induce A).Connected)
    (meet : (A ∩ S).Nonempty) :
    ports G (S \ U) A ⊆ ports (torso G (D \ S)) (S \ U) U := by
  have inU : A ∩ S ⊆ U := fun _ a => by_contra fun n => (h a.1).2 ⟨a.2, n⟩
  rintro y ⟨hy, x, hx, e⟩
  refine ⟨hy, ?_⟩
  by_cases sx : x ∈ S
  · exact ⟨x, inU ⟨hx, sx⟩, torso_edge _ e⟩
  have ax : x ∈ A \ S := ⟨hx, sx⟩
  obtain ⟨u, hu, v, hv, uv⟩ := part_exit c ax meet
  have sub : part G (A \ S) x ⊆ D \ S := by
    intro w hw
    obtain ⟨aw, nw⟩ := part_sub G _ _ hw
    exact ⟨(h aw).1, nw⟩
  exact ⟨v, inU hv, fun eq => hy.2 (eq ▸ inU hv), .inr ⟨_, sub, part_connected G ax,
    ⟨x, mem_part G ax, e⟩, ⟨u, hu, uv.symm⟩⟩⟩

variable [Finite V]

lemma Small.remove (old : Small G D S)
    (small : (ports (torso G (D \ S)) (S \ U) U).ncard ≤ 3) : Small G D (S \ U) := by
  intro A sub c
  by_cases h : (A ∩ S).Nonempty
  · exact (ncard_le_ncard (ports_after sub c h)).trans small
  have a : A ⊆ D \ S := fun x hx => ⟨(sub hx).1, fun sx => h ⟨x,hx,sx⟩⟩
  exact (ncard_le_ncard (show ports G (S \ U) A ⊆ ports G S A from
    fun _ hy => ⟨hy.1.1, hy.2⟩)).trans (old A a c)

/-- Compress all separations of order at most three away from R.
The output is allowed to be empty if there are no prescribed vertices. -/
theorem compress (G : SimpleGraph V) (h : R ⊆ D) :
    ∃ S, R ⊆ S ∧ S ⊆ D ∧ Small G D S ∧ Robust (torso G (D \ S)) S R := by
  let F := {S : Set V | R ⊆ S ∧ S ⊆ D ∧ Small G D S}
  have init : D ∈ F := by
    refine ⟨h, Subset.rfl, ?_⟩
    intro A sub c
    obtain ⟨x,hx⟩ := inhabited c
    exact ((sub hx).2 (sub hx).1).elim
  obtain ⟨S, ⟨rs, sd, small⟩, best⟩ := F.exists_min_image Set.ncard
    (Set.toFinite _) ⟨D, init⟩
  refine ⟨S, rs, sd, small, ?_⟩
  intro U sub ne
  by_contra! bad
  have next : S \ U ∈ F := ⟨fun _ xr => ⟨rs xr, fun xu => (sub xu).2 xr⟩,
    sdiff_subset.trans sd, small.remove bad⟩
  obtain ⟨x, hx⟩ := ne
  exact (not_lt.mpr (best _ next)) (ncard_lt_ncard
    ⟨sdiff_subset, fun back => (back (sub hx).1).2 hx⟩)

#print axioms Body.symm
#print axioms Link.symm
#print axioms Link.mono
#print axioms torso_edge
#print axioms part_exit
#print axioms ports_after
#print axioms Small.remove
#print axioms compress
end GNRS.Disc
