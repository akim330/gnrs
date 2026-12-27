import Proofs.Combinatorics.GNRSRealCells

/-!
# Reading a single crossing of a network edge

A continuous path from one vertex to a different vertex with no vertex
in between must stay in one closed chart. If it has speed at most one,
every position on that chart is actually visited with enough time left
to travel the remaining length. The argument uses Mathlib's
`closure_Ioo`, `isPreconnected_closed_iff` and `intermediate_value_Icc`.
In particular it allows arbitrarily many interior reversals.
-/

noncomputable section
namespace GNRS.Trace.Network
open Set SimpleGraph

variable {X V : Type*} [MetricSpace X] {G : SimpleGraph V} (N : Network X V G)
  {v w : V} {P : ℝ → X} {s t : ℝ}

/-- The tight slope and the Lipschitz height imply the matching lower
distance bound at all pairs of times in the closed interval. -/
lemma path_dist (hN : LipschitzWith 1 N.h) (e : G.Adj v w)
    (hs : s ∈ Icc 0 (N.len v w)) (ht : t ∈ Icc 0 (N.len v w)) :
    dist (N.path v w s) (N.path v w t) = |s - t| := by
  apply le_antisymm
  · simpa only [NNReal.coe_one, one_mul, Real.dist_eq] using (N.lip v w e).dist_le_mul s t
  · have h := hN.dist_le_mul (N.path v w s) (N.path v w t)
    rw [NNReal.coe_one, one_mul, Real.dist_eq, ← sub_sub_sub_cancel_right _ _ (N.h (N.pt v)),
      N.slope v w e s hs, N.slope v w e t ht] at h
    split at h
    · exact h
    · rwa [neg_sub_neg, abs_sub_comm] at h

lemma start_dist (hN : LipschitzWith 1 N.h) (e : G.Adj v w)
    (hs : s ∈ Icc 0 (N.len v w)) :
    dist (N.pt v) (N.path v w s) = s := by
  rw [← N.start v w e, N.path_dist hN e ⟨le_rfl, (N.pos v w e).le⟩ hs,
    zero_sub, abs_neg, abs_of_nonneg hs.1]

lemma finish_dist (hN : LipschitzWith 1 N.h) (e : G.Adj v w)
    (hs : s ∈ Icc 0 (N.len v w)) :
    dist (N.path v w s) (N.pt w) = N.len v w - s := by
  rw [← N.finish v w e, N.path_dist hN e hs ⟨(N.pos v w e).le, le_rfl⟩,
    abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hs.2)]

variable [Finite V]

/-- A preconnected set avoiding the vertices lies in any closed cell
it meets, since contact with a different cell forces a vertex. -/
lemma single_cell (hg : Geodesic N.Piece) (v : V) {C A : Set X}
    (hc : IsPreconnected C) (hn : ∀ w, N.pt w ∉ C)
    (ha : A ∈ N.cells) (hx : (C ∩ A).Nonempty) : C ⊆ A := by
  let R := N.cells \ {A}
  have closed : IsClosed (⋃₀ R) :=
    N.cells_finite.sdiff.isClosed_sUnion (fun _ h => N.cell_closed h.1)
  have cover : C ⊆ A ∪ (⋃₀ R) := by
    intro x _
    obtain ⟨B, hb, hy⟩ := N.cells_cover hg v x
    by_cases he : B = A
    · exact Or.inl (he ▸ hy)
    · exact Or.inr ⟨B, ⟨hb, he⟩, hy⟩
  intro x h
  by_contra ha'
  obtain ⟨z, hz, hzA, B, ⟨hb, hne⟩, hzB⟩ := isPreconnected_closed_iff.mp hc A _
    (N.cell_closed ha) closed cover hx ⟨x, h, (cover h).resolve_left ha'⟩
  obtain ⟨w, rfl⟩ := N.cell_meet hb ha hne hzB hzA
  exact hn w hz

/-- The open time interval avoids all vertices. Close it up at both ends
to find one cell containing the entire crossing. -/
lemma crossing_cell (hg : Geodesic N.Piece) (v : V)
    (hst : s < t) (hp : ContinuousOn P (Icc s t))
    (hn : ∀ r ∈ Ioo s t, ∀ u, P r ≠ N.pt u) :
    ∃ A ∈ N.cells, ∀ r ∈ Icc s t, P r ∈ A := by
  obtain ⟨m, hm⟩ := exists_between hst
  obtain ⟨A, ha, hmA⟩ := N.cells_cover hg v (P m)
  have hc : IsPreconnected (P '' Ioo s t) :=
    isPreconnected_Ioo.image P (hp.mono Ioo_subset_Icc_self)
  have hn' : ∀ u, N.pt u ∉ P '' Ioo s t := by
    rintro u ⟨r, hr, he⟩
    exact hn r hr u he
  have hsub := N.single_cell hg v hc hn' ha ⟨P m, ⟨m, hm, rfl⟩, hmA⟩
  have h : Ioo s t ⊆ Icc s t ∩ P ⁻¹' A :=
    fun r hr => ⟨Ioo_subset_Icc_self hr, hsub ⟨r, hr, rfl⟩⟩
  have h' := closure_minimal h (hp.preimage_isClosed_of_isClosed isClosed_Icc (N.cell_closed ha))
  rw [closure_Ioo hst.ne] at h'
  exact ⟨A, ha, fun _ hr => (h' hr).2⟩

/-- Distinct vertex endpoints determine the orientation of that cell. -/
lemma crossing_edge (hg : Geodesic N.Piece)
    (hst : s < t) (hp : ContinuousOn P (Icc s t))
    (hs : P s = N.pt v) (ht : P t = N.pt w) (hne : v ≠ w)
    (hn : ∀ r ∈ Ioo s t, ∀ u, P r ≠ N.pt u) :
    G.Adj v w ∧ ∀ r ∈ Icc s t, P r ∈ N.path v w '' Icc 0 (N.len v w) := by
  obtain ⟨A, ha, hA⟩ := N.crossing_cell hg v hst hp hn
  have hv := hA s ⟨le_rfl, hst.le⟩
  have hw := hA t ⟨hst.le, le_rfl⟩
  rw [hs] at hv
  rw [ht] at hw
  rcases ha with ⟨u, rfl⟩ | ⟨a, b, e, _, rfl⟩
  · exact (hne (N.injective ((mem_singleton_iff.mp hv).trans (mem_singleton_iff.mp hw).symm))).elim
  rcases N.cell_endpoints e hv with rfl | rfl <;>
    rcases N.cell_endpoints e hw with rfl | rfl
  · exact (hne rfl).elim
  · exact ⟨e, hA⟩
  · refine ⟨e.symm, ?_⟩
    intro r hr
    obtain ⟨q, hq, he⟩ := hA r hr
    exact ⟨_, ⟨sub_nonneg.mpr hq.2, (sub_le_self _ hq.1).trans_eq (N.symm _ _ e)⟩,
      (N.reverse _ _ e q hq).symm.trans he⟩
  · exact (hne rfl).elim

/-- Each new position on the straight edge had an old visit. The speed
bound leaves at least the remaining length in time before the endpoint. -/
theorem crossing_times (hg : Geodesic N.Piece) (hN : LipschitzWith 1 N.h)
    (hst : s < t) (hp : LipschitzOnWith 1 P (Icc s t))
    (hs : P s = N.pt v) (ht : P t = N.pt w) (hne : v ≠ w)
    (hn : ∀ r ∈ Ioo s t, ∀ u, P r ≠ N.pt u) :
    G.Adj v w ∧ ∀ z ∈ Icc 0 (N.len v w), ∃ r ∈ Icc s t,
      P r = N.path v w z ∧ N.len v w - z ≤ t - r := by
  obtain ⟨e, hchart⟩ := N.crossing_edge hg hst hp.continuousOn hs ht hne hn
  refine ⟨e, ?_⟩
  intro z hz
  have hdist : ContinuousOn (fun r => dist (N.pt v) (P r)) (Icc s t) :=
    (continuous_const.dist continuous_id).comp_continuousOn hp.continuousOn
  have he : dist (N.pt v) (N.pt w) = N.len v w := by
    rw [← N.finish v w e, N.start_dist hN e ⟨(N.pos v w e).le, le_rfl⟩]
  have hz' : z ∈ Icc (dist (N.pt v) (P s)) (dist (N.pt v) (P t)) := by
    rwa [hs, ht, dist_self, he]
  obtain ⟨r, hr, hrz⟩ := intermediate_value_Icc hst.le hdist hz'
  obtain ⟨q, hq, hqr⟩ := hchart r hr
  change dist (N.pt v) (P r) = z at hrz
  rw [← hqr, N.start_dist hN e hq] at hrz
  subst q
  refine ⟨r, hr, hqr.symm, ?_⟩
  have hl := hp.dist_le_mul r hr t ⟨hst.le, le_rfl⟩
  rwa [← hqr, ht, N.finish_dist hN e hz, NNReal.coe_one, one_mul, Real.dist_eq,
    abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hr.2)] at hl

#print axioms path_dist
#print axioms start_dist
#print axioms finish_dist
#print axioms single_cell
#print axioms crossing_cell
#print axioms crossing_edge
#print axioms crossing_times

end GNRS.Trace.Network
