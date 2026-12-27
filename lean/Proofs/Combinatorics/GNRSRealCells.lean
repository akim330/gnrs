import Proofs.Combinatorics.GNRSEdgeWalks

/-!
# Closed edges and connectivity of the visited vertices

A preconnected subset of a finite geodesic network determines a connected
induced subgraph on its vertices, whenever it contains at least one vertex.
The subset need not be open, path connected or a finite union of intervals.

Use the finite closed cover by single vertices and closed uphill edges.
Distinct members can meet only at vertices. Separate this cover according
to whether a member meets the reachable vertices, then apply Mathlib's
`isPreconnected_closed_iff` to force an intersection. This proves the
geometric-to-graph connectivity step used for the exterior in §8 and
for converting a time witness in §2 of `Research/GNRSChangingLengths.md`.
-/

noncomputable section
namespace GNRS.Trace.Network
open Set SimpleGraph

variable {X V : Type*} [MetricSpace X] {G : SimpleGraph V} (N : Network X V G)

/-- The closed uphill charts, together with singletons at every vertex.
The singleton terms also handle the graph on just one vertex. -/
def cells : Set (Set X) :=
  {A | (∃ v, A = {N.pt v}) ∨ ∃ v w, G.Adj v w ∧ N.height v < N.height w ∧
    A = N.path v w '' Icc 0 (N.len v w)}

lemma cells_finite [Finite V] : N.cells.Finite := by
  refine ((finite_range fun v => ({N.pt v} : Set X)).union
    (finite_range fun p : V × V => N.path p.1 p.2 '' Icc 0 (N.len p.1 p.2))).subset ?_
  rintro A (⟨v, rfl⟩ | ⟨v, w, _, _, rfl⟩)
  · exact Or.inl ⟨v, rfl⟩
  · exact Or.inr ⟨(v,w), rfl⟩

lemma cell_closed {A : Set X} (ha : A ∈ N.cells) : IsClosed A := by
  rcases ha with ⟨v, rfl⟩ | ⟨v, w, e, _, rfl⟩
  · exact isClosed_singleton
  · exact (isCompact_Icc.image (N.lip v w e).continuous).isClosed

/-- Read a downhill chart backwards to cover each step by an uphill one. -/
lemma step_covered (v w : V) (e : G.Adj v w) {s : ℝ} (hs : s ∈ Icc 0 (N.len v w)) :
    ∃ A ∈ N.cells, N.path v w s ∈ A := by
  have hp := N.pos v w e
  rw [N.tight v w e] at hp
  have hne : N.height v ≠ N.height w := (sub_ne_zero.mp (abs_pos.mp hp)).symm
  rcases hne.lt_or_gt with up | down
  · exact ⟨_, .inr ⟨v, w, e, up, rfl⟩, s, hs, rfl⟩
  · exact ⟨_, .inr ⟨w, v, e.symm, down, rfl⟩, N.len v w - s,
      ⟨sub_nonneg.mpr hs.2, (sub_le_self _ hs.1).trans_eq (N.symm _ _ e)⟩,
      (N.reverse v w e _ hs).symm⟩

/-- A trace either stays at its starting endpoint overall or has a
covered starting point, including the case of initial zero steps. -/
lemma trace_covered {p : Data X} (hp : Valid N.Piece p) :
    p.src = p.dst ∨ ∃ A ∈ N.cells, p.src ∈ A := by
  induction hp with
  | stop => exact .inl rfl
  | step h =>
    obtain ⟨v, w, e, s, t, hs, hst, ht, rfl⟩ := h
    exact .inr (N.step_covered v w e ⟨hs, hst.trans ht⟩)
  | @join p q _ _ he a b =>
    rcases a with h | h
    · change p.src = q.dst ∨ ∃ A ∈ N.cells, p.src ∈ A
      rwa [h, he]
    · exact .inr h

/-- Shortest traces to a fixed vertex leave no points outside the cover. -/
lemma cells_cover (hg : Geodesic N.Piece) (v : V) (x : X) : ∃ A ∈ N.cells, x ∈ A := by
  obtain ⟨p, hp, ha, hb, _⟩ := hg x (N.pt v)
  have h := N.trace_covered hp
  rw [ha, hb] at h
  exact h.elim (fun he => ⟨_, .inl ⟨v, rfl⟩, he⟩) id

/-- A nonvertex in a closed chart must lie in its open interval. -/
lemma cell_interior {A : Set X} {x : X} (hA : A ∈ N.cells) (hx : x ∈ A)
    (hn : ¬ ∃ v, N.pt v = x) :
    ∃ v w, G.Adj v w ∧ N.height v < N.height w ∧
      A = N.path v w '' Icc 0 (N.len v w) ∧
      ∃ s ∈ Ioo 0 (N.len v w), N.path v w s = x := by
  rcases hA with ⟨v, rfl⟩ | ⟨v, w, e, up, rfl⟩
  · exact (hn ⟨v, (mem_singleton_iff.mp hx).symm⟩).elim
  obtain ⟨s, hs, he⟩ := hx
  rcases hs.1.eq_or_lt with rfl | h
  · exact (hn ⟨v, (N.start v w e).symm.trans he⟩).elim
  rcases hs.2.eq_or_lt with rfl | h'
  · exact (hn ⟨w, (N.finish v w e).symm.trans he⟩).elim
  exact ⟨v, w, e, up, rfl, s, ⟨h,h'⟩, he⟩

/-- Distinct members of the cover can meet only at a vertex. -/
lemma cell_meet {A B : Set X} {x : X} (ha : A ∈ N.cells) (hb : B ∈ N.cells)
    (hne : A ≠ B) (hx : x ∈ A) (hy : x ∈ B) : ∃ v, N.pt v = x := by
  by_contra h
  obtain ⟨v, w, e, up, rfl, s, hs, he⟩ := N.cell_interior ha hx h
  obtain ⟨u, z, f, up', rfl, t, ht, hf⟩ := N.cell_interior hb hy h
  obtain ⟨rfl, rfl, _⟩ := N.disjoint v w u z e f up up' _ hs _ ht (he.trans hf.symm)
  exact hne rfl

/-- Only the two endpoints of a closed chart can be vertices. -/
lemma cell_endpoints {v w : V} (e : G.Adj v w) {u : V}
    (hu : N.pt u ∈ N.path v w '' Icc 0 (N.len v w)) : u = v ∨ u = w := by
  obtain ⟨t, ht, he⟩ := hu
  rcases ht.1.eq_or_lt with rfl | h
  · exact .inl (N.injective (he.symm.trans (N.start v w e)))
  rcases ht.2.eq_or_lt with rfl | h'
  · exact .inr (N.injective (he.symm.trans (N.finish v w e)))
  exact (N.interior v w e _ ⟨h,h'⟩ u he).elim

/-- Two allowed vertices in a common cell are equal or adjacent.
In either case the connecting walk stays in the allowed vertex set. -/
lemma cell_reachable {U : Set V} {a b : U} {A : Set X} (hA : A ∈ N.cells)
    (ha : N.pt a.val ∈ A) (hb : N.pt b.val ∈ A) : (G.induce U).Reachable a b := by
  rcases hA with ⟨v, rfl⟩ | ⟨v, w, e, _, rfl⟩
  · have he : a = b :=
      Subtype.ext (N.injective ((mem_singleton_iff.mp ha).trans (mem_singleton_iff.mp hb).symm))
    rw [he]
  rcases N.cell_endpoints e ha with h | h <;> rcases N.cell_endpoints e hb with k | k
  · rw [show a = b from Subtype.ext (h.trans k.symm)]
  · exact Adj.reachable (show G.Adj a.val b.val by rwa [h, k])
  · exact Adj.reachable (show G.Adj a.val b.val by rw [h, k]; exact e.symm)
  · rw [show a = b from Subtype.ext (h.trans k.symm)]

/-- Any vertex set containing all vertices visited by a preconnected set
connects each pair of its visited vertices in the induced subgraph. -/
theorem induced_reachable [Finite V] (hg : Geodesic N.Piece) {C : Set X}
    (hc : IsPreconnected C) {U : Set V} (hu : ∀ v, N.pt v ∈ C → v ∈ U)
    (a b : U) (ha : N.pt a.val ∈ C) (hb : N.pt b.val ∈ C) :
    (G.induce U).Reachable a b := by
  classical
  by_contra h
  let hit := fun A : Set X => ∃ v : U, N.pt v.val ∈ A ∧ (G.induce U).Reachable a v
  let L := {A ∈ N.cells | hit A}
  let R := {A ∈ N.cells | ¬ hit A}
  have lclosed : IsClosed (⋃₀ L) :=
    (N.cells_finite.subset (show L ⊆ N.cells from fun _ h => h.1)).isClosed_sUnion
      (fun _ h => N.cell_closed h.1)
  have rclosed : IsClosed (⋃₀ R) :=
    (N.cells_finite.subset (show R ⊆ N.cells from fun _ h => h.1)).isClosed_sUnion
      (fun _ h => N.cell_closed h.1)
  have cover : C ⊆ (⋃₀ L) ∪ (⋃₀ R) := by
    intro x _
    obtain ⟨A, hA, hx⟩ := N.cells_cover hg a.val x
    by_cases k : hit A
    · exact .inl ⟨A, ⟨hA, k⟩, hx⟩
    · exact .inr ⟨A, ⟨hA, k⟩, hx⟩
  have ha' : N.pt a.val ∈ ⋃₀ L :=
    ⟨{N.pt a.val}, ⟨.inl ⟨_, rfl⟩, a, rfl, .rfl⟩, rfl⟩
  have hb' : N.pt b.val ∈ ⋃₀ R := by
    refine ⟨{N.pt b.val}, ⟨.inl ⟨_, rfl⟩, ?_⟩, rfl⟩
    rintro ⟨w, hw, hr⟩
    have hw' : w = b := Subtype.ext (N.injective (mem_singleton_iff.mp hw))
    exact h (hw' ▸ hr)
  -- An intersection between the two groups must be at a vertex in C.
  -- Stepping inside the left cell then makes the right one reachable too.
  obtain ⟨x, hx, ⟨A, ⟨hA, hhit⟩, h₁⟩, ⟨B, ⟨hB, hmiss⟩, h₂⟩⟩ :=
    isPreconnected_closed_iff.mp hc _ _ lclosed rclosed cover ⟨_, ha, ha'⟩ ⟨_, hb, hb'⟩
  obtain ⟨v, rfl⟩ := N.cell_meet hA hB (fun e => hmiss (e ▸ hhit)) h₁ h₂
  obtain ⟨w, hw, hr⟩ := hhit
  exact hmiss ⟨⟨v, hu v hx⟩, h₂, hr.trans (N.cell_reachable hA hw h₁)⟩

#print axioms cells_finite
#print axioms cell_closed
#print axioms step_covered
#print axioms trace_covered
#print axioms cells_cover
#print axioms cell_interior
#print axioms cell_meet
#print axioms cell_endpoints
#print axioms cell_reachable
#print axioms induced_reachable

end GNRS.Trace.Network
