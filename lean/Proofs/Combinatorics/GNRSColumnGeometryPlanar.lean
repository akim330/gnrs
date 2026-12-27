import Proofs.Combinatorics.GNRSColumnGeometryUnfold
import Proofs.Combinatorics.GNRSColumnGeometryFlat

/-!
# From the two forbidden minors to an arbitrary rooted contour

Induct on the number of retained labels. A separator of order at most
two gives smaller completed pieces, with the additional edge supplied
by contracting a component on the other side. Glue their rotations in
opposite orders at the two attachment vertices.

In the remaining case contract an edge whose endpoints leave a
two-connected remainder. In the smaller rotation, alternation between
the two families of incidences is impossible. Disjoint paths would
contradict the rotation's intersection identity, and their absence
would yield a rooted four-cycle and hence a K₃,₃ minor. Three shared
neighbors give K₅ instead. Separate the two consecutive blocks and
restore any common edges with opposite orders at their two ends.

The resulting rotations work simultaneously for all choices of the
positive lengths, the root and the shortest-path predecessor tree.
This establishes the combinatorial input in the contour construction
of the pinned planar source, geometry.tex.
-/

noncomputable section
open scoped Classical
namespace GNRS.Column
open SimpleGraph Trace Set

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {S : Set V}

/-- Isolated labels require no local comparisons. -/
private lemma rotation_start (sup : Supported G S) (size : S.ncard ≤ 1) :
    Nonempty (Rotation G) := by
  have vac (x y : V) : ¬G.Adj x y := fun e =>
    e.ne (ncard_le_one_iff_subsingleton.mp size (sup e) (sup e.symm))
  refine ⟨⟨fun _ _ => 0,?_,?_⟩⟩
  · intro x i hi
    exact (vac _ _ hi).elim
  · intro c d _ _
    simp [Spin.pair]

/-- At two or three retained vertices, any edge leaves a remainder
of at most one vertex. Thus the same contraction step applies. -/
private lemma rotation_edge (three : Robust G S 3) (size : 2 ≤ S.ncard) :
    ∃ x ∈ S, ∃ y ∈ S, G.Adj x y ∧ Robust G (S \ {x,y}) 2 := by
  by_cases large : 4 ≤ S.ncard
  · exact contractible_edge G S large three
  obtain ⟨x,hx⟩ := (ncard_pos (s := S)).mp (by omega)
  obtain ⟨y,hy,e⟩ := neighbor_on (three.preconnected (by decide)) size hx
  have sub : ({x,y} : Set V) ⊆ S := insert_subset_iff.mpr ⟨hx,singleton_subset_iff.mpr hy⟩
  have one : (S \ {x,y}).ncard ≤ 1 := by
    rw [ncard_sdiff sub,ncard_pair e.ne]
    omega
  refine ⟨x,hx,y,hy,e,?_⟩
  intro T _ i j
  have eq : i = j := Subtype.ext
    (ncard_le_one_iff_subsingleton.mp one i.property.1 j.property.1)
  exact eq ▸ Reachable.rfl

/-- Induction with a fixed ambient type. Labels removed at earlier
stages are isolated and can safely be retained by all sums. -/
theorem rotation_supported (sup : Supported G S) (ex : TwoExcluded G) :
    Nonempty (Rotation G) := by
  induction hn : S.ncard using Nat.strong_induction_on generalizing S G with
  | ind n ih =>
    have smaller (H : SimpleGraph V) (U : Set V) (small : U.ncard < S.ncard)
        (supported : Supported H U) (excluded : TwoExcluded H) : Nonempty (Rotation H) :=
      ih U.ncard (small.trans_eq hn) supported excluded rfl
    by_cases size : 2 ≤ S.ncard
    · by_cases three : Robust G S 3
      · obtain ⟨x,hx,y,hy,edge,two⟩ := rotation_edge three size
        have smallerSet : S \ {y} ⊂ S :=
          ⟨sdiff_subset,fun h => (h hy).2 rfl⟩
        obtain ⟨D⟩ := smaller _ _ (Set.ncard_lt_ncard smallerSet)
          (Fold.supported sup hx) (Fold.excluded ex edge)
        obtain ⟨L⟩ := Fold.arranged sup ex edge two D
        exact L.unfold_rotation edge.ne
      · exact rotation_of_cut sup ex three smaller
    · exact rotation_start sup (by omega)

/-- A flat cyclic system on every finite graph excluding the two
ordinary branch-set minors, including the disconnected case. -/
theorem rotation_of_excluded (ex : TwoExcluded G) : Nonempty (Rotation G) :=
  rotation_supported (S := Set.univ) (fun _ _ _ => Set.mem_univ _) ex

/-- The required leaf order for any given rooted predecessor tree.
Neither a drawing nor a choice of rotation is supplied as a hypothesis. -/
theorem Root.contour_of_excluded {l : V → V → ℝ} {o : V}
    (R : Root G l o) (ex : TwoExcluded G) : Nonempty R.Contour :=
  R.contour_of_rotation (rotation_of_excluded ex)

#print axioms rotation_start
#print axioms rotation_edge
#print axioms rotation_supported
#print axioms rotation_of_excluded
#print axioms Root.contour_of_excluded

end GNRS.Column
