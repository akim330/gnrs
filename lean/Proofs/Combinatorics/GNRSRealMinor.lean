import Proofs.Combinatorics.GNRSRealIncident
import Proofs.Combinatorics.GNRSRealSuppression

/-!
# Finite subdivisions preserve exclusions of minors of minimum degree at least three

Remove the marked interior points
one by one. Each removal suppresses a vertex of degree at most two, so
`GNRS.Problem.Suppression.preserves` transfers the branch sets. Once only
original vertices remain, their projection into the old graph is an
injective map preserving every remaining edge.

The argument even permits omission of original vertices from the marked
set. No connectedness of the subdivision is needed for minor exclusion.
-/

noncomputable section
namespace GNRS.Trace.Tight
open SimpleGraph Problem

variable {V : Type*} {G : SimpleGraph V} (T : Tight G) (S : Finset T.Point)

/-- If the mesh has no interior marks, its edges map to original edges. -/
lemma minor_vertices {W : Type*} {H : SimpleGraph W}
    (hv : ∀ x : S, ∃ v, x.val = .vertex v) (hm : Minor H (T.subdivision S)) :
    Minor H G := by
  have low (x : S) : Point.vertex (T := T) (T.lower x.val) = x.val := by
    obtain ⟨v, he⟩ := hv x
    rw [he]
    rfl
  have eq (x : S) : T.lower x.val = T.upper x.val := by
    obtain ⟨v, he⟩ := hv x
    rw [he]
    rfl
  apply hm.injective_map (fun x => T.lower x.val)
  · intro x y h
    exact Subtype.ext ((low x).symm.trans ((congrArg Point.vertex h).trans (low y)))
  · intro x y e
    rcases e with h | h <;> obtain ⟨a⟩ := h
    · rw [a.lower_src, eq y, a.upper_dst]
      exact a.e
    · rw [a.lower_src, eq x, a.upper_dst]
      exact a.e.symm

/-- Erasing an interior mark preserves all old edges on the remaining
points and adds an edge between its neighbors when both are present. -/
lemma erase_interior [DecidableEq T.Point] {v w : V} {e : G.Adj v w} {up : T.h v < T.h w}
    {t : ℝ} {ht : t ∈ Set.Ioo 0 (T.len v w)} {d : S}
    (hd : d.val = .inside v w e up t ht) :
    Suppression (T.subdivision S) (T.subdivision (S.erase d.val))
      (keep (Finset.erase_subset d.val S)) d := by
  refine ⟨?_, fun _ _ => keep_edge _, ?_, fun _ _ _ => incident_degree hd⟩
  · intro x hx
    have hxd : x.val ≠ d.val := fun h => hx (Subtype.ext h)
    exact ⟨⟨x.val, Finset.mem_erase.mpr ⟨hxd, x.property⟩⟩, rfl⟩
  · exact fun _ _ => merge_edge _ hd (Finset.notMem_erase _ _)

/-- Every minor of minimum degree at least three in the subdivision
already exists in the original graph. -/
theorem sub_three {W : Type*} {H : SimpleGraph W} (hh : ThreeNeighbors H)
    (hm : Minor H (T.subdivision S)) : Minor H G := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : ∀ x : S, ∃ v, x.val = .vertex v
    · exact T.minor_vertices S h hm
    push Not at h
    obtain ⟨d, hd⟩ := h
    have remove := ih (S.erase d.val) (Finset.erase_ssubset d.property)
    cases he : d.val with
    | vertex v => exact (hd v he).elim
    | inside v w e up t ht => exact remove ((T.erase_interior S he).preserves hh hm)

/-- Any clique minor of order at least four in the subdivision gives one
in the original graph, in the branch-set convention of the GNRS target. -/
theorem sub_clique {k : ℕ} (hk : 4 ≤ k)
    (hm : Minor (⊤ : SimpleGraph (Fin k)) (T.subdivision S)) :
    Minor (⊤ : SimpleGraph (Fin k)) G :=
  T.sub_three S (Suppression.three_clique hk) hm

/-- Excluding a fixed clique of order at least four is stable under
arbitrary finite refinements of the metric graph. -/
theorem sub_excludes {k : ℕ} (hk : 4 ≤ k) (h : ¬ Minor (⊤ : SimpleGraph (Fin k)) G) :
    ¬ Minor (⊤ : SimpleGraph (Fin k)) (T.subdivision S) :=
  fun hm => h (T.sub_clique S hk hm)

#print axioms minor_vertices
#print axioms erase_interior
#print axioms sub_three
#print axioms sub_clique
#print axioms sub_excludes

end GNRS.Trace.Tight
