import Proofs.Combinatorics.GNRSRealMinor
import Proofs.Combinatorics.GNRSRadialLaw

/-!
# Both forbidden minors survive the suppression argument

The clique and the complete bipartite graph are treated by the same
minimum-degree condition. No embedding of either graph is required.
-/

noncomputable section
namespace GNRS.Trace
open SimpleGraph Problem

/-- The whole opposite class gives three neighbors, on either side. -/
lemma three_bipartite : ThreeNeighbors (completeBipartiteGraph (Fin 3) (Fin 3)) := by
  rintro (i | i)
  · exact ⟨.inr 0, .inr 1, .inr 2, by simp [completeBipartiteGraph]⟩
  · exact ⟨.inl 0, .inl 1, .inl 2, by simp [completeBipartiteGraph]⟩

/-- Closed under the refinements used both to tighten the original
height and to insert all exterior and witness marks. -/
theorem Tight.sub_two {V : Type*} {G : SimpleGraph V} (T : Tight G)
    (S : Finset T.Point) (ex : TwoExcluded G) : TwoExcluded (T.subdivision S) :=
  ⟨T.sub_excludes S (by decide : 4 ≤ 5) ex.1, fun m => ex.2 (T.sub_three S three_bipartite m)⟩

#print axioms three_bipartite
#print axioms Tight.sub_two

end GNRS.Trace
