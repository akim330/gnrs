import Proofs.Combinatorics.GNRSGridInterfaces

/-!
# Passing from path arrays to linkages

Between any two rows, take a path within each column between the
chosen contacts. The order of the two contacts may vary by column.
A grid found in a spanning subgraph lifts to the host graph with
the identical branch sets.
-/

namespace GNRS.Grid
open SimpleGraph

variable {V : Type*} {G H : SimpleGraph V} {r k n : ℕ}

/-- Two vertices of a path set can be joined within that set.
Go back to the start and out to the other vertex, then erase loops. -/
lemma PathSet.connect {C : Set V} {a b : V} (h : PathSet G C) (ha : a ∈ C) (hb : b ∈ C) :
    ∃ p : G.Walk a b, p.IsPath ∧ ∀ z ∈ p.support, z ∈ C := by
  classical
  obtain ⟨x, y, p, _, rfl⟩ := h
  let q := (p.takeUntil a ha).reverse.append (p.takeUntil b hb)
  refine ⟨q.bypass, q.bypass_isPath, fun z hz ↦ ?_⟩
  rcases (Walk.mem_support_append_iff _ _).mp (q.support_bypass_subset_support hz) with h | h
  · exact p.support_takeUntil_subset_support ha (by simpa using h)
  · exact p.support_takeUntil_subset_support hb h

/-- Use one subpath per column. The columns are disjoint, so each
linkage is vertex-disjoint even at the chosen contacts. -/
theorem ArrayPaths.linked (arr : ArrayPaths G r k) : LinkedPaths G r k := by
  obtain ⟨P, Q, hp, hq, dp, dq, hit⟩ := arr
  refine ⟨P, hp, dp, ?_⟩
  intro i j _
  choose a ha hqa using hit i
  choose b hb hqb using hit j
  choose p hpath hin using fun t ↦ (hq t).connect (hqa t) (hqb t)
  refine ⟨a, b, p, fun t ↦ ⟨ha t, hb t, hpath t⟩, ?_⟩
  intro s t hst z hz hz'
  exact Set.disjoint_left.mp (dq s t hst) (hin s z hz) (hin t z hz')

/-- Adding edges keeps connectivity and all the witnessing edges.
The branch assignment is definitionally unchanged. -/
def Model.mono (M : Model G n) (le : G ≤ H) : Model H n where
  branch := M.branch
  connected z := (M.connected z).mono (fun _ _ h ↦ le h)
  disjoint := M.disjoint
  edge z t h := by
    obtain ⟨a, ha, b, hb, e⟩ := M.edge z t h
    exact ⟨a, ha, b, hb, le e⟩

#print axioms PathSet.connect
#print axioms ArrayPaths.linked
#print axioms Model.mono

end GNRS.Grid
