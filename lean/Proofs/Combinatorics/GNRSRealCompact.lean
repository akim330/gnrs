import Proofs.Combinatorics.GNRSRealNetwork
import Proofs.Combinatorics.GNRSWalkEstimate

/-!
# Finite meshes on the geometric graph

The geometric graph is the union of its vertices and finitely many
continuous images of closed intervals. Keeping the vertices explicitly
handles the connected graph on a single vertex. Mathlib's
`IsCompact.finite_cover_balls` then gives a common finite mesh for all
the tests of §3 of `Research/GNRSChangingLengths.md`.
-/

noncomputable section
namespace GNRS.Trace.Tight
open SimpleGraph Windows

variable {V : Type*} {G : SimpleGraph V} (T : Tight G)

/-- The vertices and the uphill charts cover the entire space. -/
theorem cover :
    Set.univ = Set.range (Point.vertex (T := T)) ∪
      ⋃ (v : V) (w : V) (e : G.Adj v w) (up : T.h v < T.h w),
        T.edge e up '' Set.Icc 0 (T.len v w) := by
  symm
  apply Set.eq_univ_of_forall
  intro x
  cases x with
  | vertex v => exact .inl ⟨v, rfl⟩
  | inside v w e up t ht =>
    right
    exact Set.mem_iUnion.mpr ⟨v, Set.mem_iUnion.mpr ⟨w, Set.mem_iUnion.mpr ⟨e,
      Set.mem_iUnion.mpr ⟨up, t, ⟨ht.1.le, ht.2.le⟩, T.edge_inside e up ht⟩⟩⟩⟩

variable [Fintype V]

instance compact : CompactSpace T.Point where
  isCompact_univ := by
    rw [T.cover]
    refine (Set.finite_range _).isCompact.union ?_
    exact isCompact_iUnion fun v => isCompact_iUnion fun w =>
      isCompact_iUnion fun e => isCompact_iUnion fun up =>
        isCompact_Icc.image (T.edge_lip e up).continuous

/-- Include all graph vertices and any additional prescribed finite list
(e.g. breakpoints of the root distance) in the finite net. -/
theorem finite_net (W : Finset T.Point) {δ : ℝ} (hδ : 0 < δ) :
    ∃ S : Finset T.Point, W ⊆ S ∧ (∀ v, T.network.pt v ∈ S) ∧
      ∀ x : T.Point, ∃ y ∈ S, dist x y < δ := by
  classical
  obtain ⟨U, _, hU, hcover⟩ := (isCompact_univ (X := T.Point)).finite_cover_balls hδ
  refine ⟨W ∪ Finset.univ.image T.network.pt ∪ hU.toFinset, ?_, ?_, ?_⟩
  · exact fun _ h => Finset.mem_union_left _ (Finset.mem_union_left _ h)
  · intro v
    exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ v)))
  · intro x
    obtain ⟨y, hy⟩ := Set.mem_iUnion.mp (hcover (Set.mem_univ x))
    obtain ⟨hyU, hd⟩ := Set.mem_iUnion.mp hy
    exact ⟨y, Finset.mem_union_right _ (hU.mem_toFinset.mpr hyU), Metric.mem_ball.mp hd⟩

/-- The mesh clause of `Windows.SelectedCenters.Setup`. The same finite
set works at every level and test. Empty lists are allowed. -/
theorem test_mesh (W : Finset T.Point) (levels tests : Finset ℕ) (K : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset T.Point, W ⊆ S ∧ (∀ v, T.network.pt v ∈ S) ∧
      ∀ j ∈ levels, ∀ n ∈ tests, ∀ x : T.Point, ∃ y ∈ S,
        dist x y ≤ ε * Table.radius K j n / 10000 := by
  classical
  let r (p : ℕ × ℕ) := ε * Table.radius K p.1 p.2 / 10000
  -- Adjoining a dummy index keeps the minimum defined for empty lists.
  let I := insert (0, 0) (levels ×ˢ tests)
  obtain ⟨p, _, hp⟩ := Finset.exists_min_image I r (Finset.insert_nonempty _ _)
  have hr : 0 < r p :=
    div_pos (mul_pos hε (Table.radius_pos _ _ _)) (by norm_num)
  obtain ⟨S, hW, hV, hS⟩ := T.finite_net W hr
  refine ⟨S, hW, hV, ?_⟩
  intro j hj n hn x
  obtain ⟨y, hy, hxy⟩ := hS x
  exact ⟨y, hy, hxy.le.trans (hp (j,n) (Finset.mem_insert_of_mem (Finset.mem_product.mpr ⟨hj,hn⟩)))⟩

#print axioms cover
#print axioms compact
#print axioms finite_net
#print axioms test_mesh

end GNRS.Trace.Tight
