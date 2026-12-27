import Proofs.Combinatorics.GNRSGridArray
import Proofs.Combinatorics.GNRSGridCorner
import Proofs.Combinatorics.GNRSGridCross
import Proofs.Combinatorics.GNRSGridMinimal

/-!
# Placing a grid relative to a given well-linked set

An edge-minimal spanning subgraph preserving well-linkedness of
`X` keeps every sufficiently large grid close to `X` in the sense
of the test separations. This argument uses the same model for all
tests. A cross may be chosen separately for each test.
-/

namespace GNRS.Grid
open SimpleGraph
universe u
variable {V : Type u} {G H : SimpleGraph V} {X A B : Set V} {r n : ℕ}

/-- A test in the host is still a separation after deleting edges. -/
lemma Separation.restrict (sep : Separation G A B) (le : H ≤ G) : Separation H A B :=
  ⟨sep.cover, fun x hx y hy e => sep.apart x hx y hy (le e)⟩

/-- Reversing the test and putting all of `X` on the first side
costs at most the number of points of `X` on the original first
side. Adding to a closed side only shrinks the opposite open side. -/
private lemma enlarge [Fintype V] (sep : Separation G A B) (X : Set V) :
    Separation G (B ∪ X) A ∧
    ((B ∪ X) ∩ A).ncard ≤ (A ∩ B).ncard + (X ∩ A).ncard := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [Set.union_right_comm,Set.union_comm B A,sep.cover,Set.univ_union]
  · intro x hx y hy edge
    have cover : x ∈ A ∪ B := by rw [sep.cover]; trivial
    exact sep.apart y ⟨hy.1,fun h => hy.2 (Or.inl h)⟩ x
      ⟨cover.resolve_left hx.2,hx.2⟩ edge.symm
  · rw [Set.union_inter_distrib_right, Set.inter_comm B A]
    exact Set.ncard_union_le _ _

/-- Control in a minimal graph. For each test of order `s < r`,
failure of an intact cross puts at least `n-s` representatives on
the small side. Enlarging the reversed separation gives a remote
side of order at most `2s`, contradicting the two-set lemma. -/
theorem Model.tracks_of_minimal [Fintype V] (M : Model G n)
    (pos : 0 < r) (large : 6*r ≤ n) (linked : WellLinked G X)
    (minimal : ∀ x y, G.Adj x y → ¬ WellLinked (G.deleteEdges {s(x,y)}) X) :
    M.Tracks X r := by
  obtain ⟨Y,card,other,side⟩ := M.representatives (by omega)
  intro A B sep small few
  rcases side A B sep (by omega) with cross | many
  · exact cross
  obtain ⟨rev,bound⟩ := enlarge sep X
  exact (no_remote (m := 2*r) (by omega) linked minimal other (by omega) rev
    (by omega) Set.subset_union_right (by omega)).elim

/-- Keep the prescribed side length when it is large enough for
the two-set argument. Restore the host edges without changing the
branches. The same threshold for the ordinary grid suffices. -/
theorem control_at (grid : Uncontrolled.{u}) (r n : ℕ) (hr : 0 < r) (large : 6*r ≤ n) :
    ∃ k : ℕ, ∀ {V : Type u} [Fintype V] {G : SimpleGraph V} {X : Set V},
      WellLinked G X → k ≤ X.ncard → ∃ M : Model G n, M.Tracks X r := by
  obtain ⟨k,force⟩ := grid n (by omega)
  refine ⟨k,?_⟩
  intro V _ G X linked size
  obtain ⟨H,le,keep,minimal⟩ := edge_minimal (fun H => WellLinked H X) linked
  obtain ⟨M⟩ := force keep size
  refine ⟨M.mono le,?_⟩
  intro A B sep
  exact M.tracks_of_minimal hr large keep minimal A B (sep.restrict le)

/-- A bound for an ordinary grid of side `6*r` suffices for control
at order `r`. The model is chosen before any separation is tested. -/
theorem control_of_uncontrolled (grid : Uncontrolled.{u}) : Controlled.{u} := by
  intro r hr
  obtain ⟨k,force⟩ := control_at grid r (6*r) hr le_rfl
  exact ⟨k,fun linked size => ⟨6*r,by omega,force linked size⟩⟩

#print axioms Separation.restrict
#print axioms enlarge
#print axioms Model.tracks_of_minimal
#print axioms control_at
#print axioms control_of_uncontrolled
end GNRS.Grid
