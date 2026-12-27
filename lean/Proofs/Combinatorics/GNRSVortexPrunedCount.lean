import Proofs.Combinatorics.GNRSVortexPrune
import Mathlib.Data.Set.Card

/-!
# Pruning removes one edge per discarded vertex

For a decreasing parent map in a finite graph, suppose the retained
set is upward closed, contains all roots and contains every endpoint
of the additional graph edges. A discarded edge is precisely the
outgoing edge of a discarded vertex. The lower endpoint cannot point
back, so each such edge is counted exactly once.
-/

noncomputable section
namespace GNRS.Vortex.Descent
open SimpleGraph

variable {W : Type*} (D : Descent W) {K : Set W} {H : SimpleGraph W}
  {R : Set (Sym2 W)}

/-- Outgoing edge, viewed as an unordered pair. -/
def branch (x : W) : Sym2 W := s(x, D.parent x)

lemma branch_injective : Function.Injective D.branch := by
  intro x y e
  rcases Sym2.eq_iff.mp e with ⟨he, _⟩ | ⟨hx, hy⟩
  · exact he
  by_contra ne
  have h := D.lower x (fun eq => ne (eq.symm.trans hy))
  have h' := D.lower y (fun eq => ne (hx.trans eq))
  rw [hy] at h
  rw [← hx] at h'
  exact h.not_ge h'.le

namespace Pruned

variable {D} (p : D.Pruned H K)
  (kept : ∀ x y, s(x, y) ∈ R ↔ x ∈ K ∧ y ∈ K ∧ H.Adj x y)

include kept in
lemma kept_subset : R ⊆ H.edgeSet := by
  intro e he
  induction e using Sym2.inductionOn with
  | _ x y => exact ((kept _ _).mp he).2.2

include p kept

/-- Characterization as an image, without counting orientations. -/
theorem discarded : H.edgeSet \ R = D.branch '' Kᶜ := by
  ext e
  induction e using Sym2.inductionOn with
  | _ x y =>
    constructor
    · rintro ⟨he, hn⟩
      have edge : H.Adj x y := he
      have hf : D.graph.Adj x y := by
        by_contra bad
        exact hn ((kept _ _).mpr ⟨p.extra _ _ edge bad,
          p.extra _ _ edge.symm (fun h => bad h.symm), edge⟩)
      rcases hf.2 with h | h
      · refine ⟨x, ?_, by rw [branch, h]⟩
        intro hx
        exact hn ((kept _ _).mpr ⟨hx, h ▸ p.up x hx, edge⟩)
      · refine ⟨y, ?_, by rw [branch, h, Sym2.eq_swap]⟩
        intro hy
        exact hn ((kept _ _).mpr ⟨h ▸ p.up y hy, hy, edge⟩)
    · rintro ⟨z, hz, h⟩
      rw [← h]
      exact ⟨p.sub (D.step (fun e => hz (p.roots z e))), fun he => hz ((kept _ _).mp he).1⟩

/-- Exact change of the number of edges under pruning. -/
theorem count [Finite W] : Kᶜ.ncard + R.ncard = H.edgeSet.ncard := by
  have hc := Set.ncard_sdiff_add_ncard_of_subset (kept_subset kept)
  rwa [p.discarded kept, Set.ncard_image_of_injective _ D.branch_injective] at hc

#print axioms branch_injective
#print axioms kept_subset
#print axioms discarded
#print axioms count

end Pruned
end GNRS.Vortex.Descent
