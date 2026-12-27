import Proofs.Combinatorics.GNRSVortexGuard

/-!
# Completing the terminal labels while preserving marked branches

Always give priority to an unassigned vertex in a marked branch.
The branch has a terminal, so a walk inside the branch crosses the
boundary of the unassigned set. Such an edge necessarily belongs
to the base, since its first endpoint is not a terminal. Once no
marked vertex remains, use connectivity of the whole host.
-/

noncomputable section
namespace GNRS.Vortex
open SimpleGraph Problem Steiner

variable {V I : Type*} {G F : SimpleGraph V} {Z U : Set V}
  {A : I → Set V} {f : V → Z}

/-- A walk from a point of a set to its complement crosses an edge
of the boundary. This works also on any induced branch graph. -/
lemma boundary {x z : V} (p : G.Walk x z) (hx : x ∈ U) (hz : z ∉ U) :
    ∃ v ∈ U, ∃ w ∉ U, G.Adj v w := by
  induction p with
  | nil => exact (hz hx).elim
  | @cons x y z e p ih =>
    by_cases hy : y ∈ U
    · exact ih hy hz
    · exact ⟨x, hx, y, hy, e⟩

namespace Base

variable (D : Base G Z F) (gc : G.Connected) (hz : Z.Nonempty)
  (hc : ∀ i, (G.induce (A i)).Connected)
  (hd : ∀ i j, i ≠ j → Disjoint (A i) (A j))
  (meet : ∀ i, ∃ x ∈ A i, x ∈ Z)

include D gc hz hc hd meet

/-- Inside a marked branch use a boundary edge inside that same
branch. Disjointness then guarantees the preservation condition for
every branch simultaneously. -/
lemma step (H : Guarded F Z A U f) (hu : U.Nonempty) :
    ∃ x ∈ U, ∃ y ∉ U, F.Adj x y ∧ ∀ i, x ∈ A i → y ∈ A i := by
  by_cases hm : ∃ i, ∃ v ∈ A i, v ∈ U
  · obtain ⟨i, v, hv, hu⟩ := hm
    obtain ⟨z, hi, hz⟩ := meet i
    obtain ⟨p⟩ := (hc i).preconnected ⟨v, hv⟩ ⟨z, hi⟩
    obtain ⟨x, hx, y, hy, e⟩ := boundary (U := {x : A i | (x : V) ∈ U}) p hu
      (H.fixed ⟨z, hz⟩).1
    have he := (D.cover x y e).resolve_right fun h => H.outside hx h.1
    refine ⟨x, hx, y, hy, he, ?_⟩
    intro j hj
    have hji : j = i := by
      by_contra ne
      exact Set.disjoint_left.mp (hd j i ne) hj x.property
    exact hji.symm ▸ y.property
  · obtain ⟨x, hx⟩ := hu
    obtain ⟨z, hz⟩ := hz
    obtain ⟨p⟩ := gc x z
    obtain ⟨v, hv, w, hw, e⟩ := boundary p hx (H.fixed ⟨z, hz⟩).1
    have he := (D.cover v w e).resolve_right fun h => H.outside hv h.1
    exact ⟨v, hv, w, hw, he, fun i hi => (hm ⟨i, v, hi, hv⟩).elim⟩

/-- Each attachment decreases the cardinality of the unassigned set.
The index type of the marked branches need not itself be finite. -/
theorem fill [Finite V] {U : Set V} {f : V → Z} (H : Guarded F Z A U f) :
    ∃ g : V → Z, Guarded F Z A ∅ g := by
  rcases U.eq_empty_or_nonempty with h | hu
  · subst U
    exact ⟨f, H⟩
  obtain ⟨x, hx, y, hy, e, safe⟩ := D.step gc hz hc hd meet H hu
  obtain ⟨g, hg⟩ := H.attach hx hy e safe
  exact fill hg
termination_by U.ncard
decreasing_by exact Set.ncard_sdiff_singleton_lt_of_mem hx

/-- A single globally connected-fiber contraction keeps all labels
inside their marked branches. -/
theorem preserve [Finite V] :
    ∃ f : V → Z, Labeled F Z ∅ f ∧ ∀ i, ∀ x ∈ A i, (f x : V) ∈ A i := by
  obtain ⟨f, h⟩ := Guarded.start F A hz
  obtain ⟨g, hg⟩ := D.fill gc hz hc hd meet h
  exact ⟨g, hg.toLabeled, fun i x hx => hg.keep i x hx (Set.notMem_empty _)⟩

end Base

#print axioms boundary
#print axioms Base.step
#print axioms Base.fill
#print axioms Base.preserve

end GNRS.Vortex
