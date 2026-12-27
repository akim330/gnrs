import Proofs.Combinatorics.GNRSVortexNoInterlace

/-!
# Contracting only edges of designated regions

Choose as many contractions as possible from a prescribed set U.
This keeps the matching unchanged on a hub disjoint from U, and
the new places coarsen the old places. Maximality forces all edges
of U to have their ends in a common new place, even if some are
not themselves used in the contraction.
-/

noncomputable section
namespace GNRS.Vortex.FlagMap.Plane
open SimpleGraph

variable {W I : Type*} {G : SimpleGraph W} {D : FlagMap G I}
  {R : Set (Sym2 W)} (p : D.Plane R)

include p

/-- Maximize among contractions confined to the allowed edges,
using Mathlib's maximal-element lemma on a finite set. -/
theorem fill [Finite W] [Finite I] (U : Set (Sym2 W)) :
    ∃ S, R ⊆ S ∧ S ⊆ R ∪ U ∧ D.Plane S ∧
      (∀ i j, D.place R i = D.place R j → D.place S i = D.place S j) ∧
      ∀ i, D.edge i ∈ U → D.place S (D.a i) = D.place S i := by
  let choices : Set (Set (Sym2 W)) := {S | R ⊆ S ∧ S ⊆ R ∪ U ∧ D.Plane S ∧
    ∀ i j, D.place R i = D.place R j → D.place S i = D.place S j}
  have initial : R ∈ choices :=
    ⟨Set.Subset.rfl, Set.subset_union_left, p, fun _ _ h => h⟩
  obtain ⟨S, ⟨sub, inside, q, coarse⟩, maximal⟩ :=
    (Set.toFinite choices).exists_maximal ⟨R, initial⟩
  refine ⟨S, sub, inside, q, coarse, ?_⟩
  intro i hi
  by_contra ne
  have step : insert (D.edge i) S ∈ choices :=
    ⟨sub.trans (Set.subset_insert _ _), Set.insert_subset (.inr hi) inside,
      q.contract ne, fun _ _ h => q.coarser ne (coarse _ _ h)⟩
  have small : insert (D.edge i) S ⊆ S := maximal step (Set.subset_insert _ _)
  exact ne (D.place_a (small (Set.mem_insert _ _)))

variable {A : Set W}
  (joined : ∀ i, D.tail i ∈ A → D.tail (D.a i) ∈ A → D.place R (D.a i) = D.place R i)

include joined

/-- The local equality on each edge of an induced walk passes to
flags at its endpoints. -/
lemma transport {u v : A} (q : (G.induce A).Walk u v)
    {i j : I} (hi : D.tail i = u.val) (hj : D.tail j = v.val) :
    D.place R i = D.place R j := by
  induction q generalizing i with
  | nil => exact p.based (hi.trans hj.symm)
  | @cons u v w e _ ih =>
    obtain ⟨r, hr, hr'⟩ := D.onto u v e
    have same := joined r (hr.symm ▸ u.property) (hr'.symm ▸ v.property)
    exact (p.based (hi.trans hr.symm)).trans (same.symm.trans (ih hr' hj))

/-- Every connected induced region with all its edges allowed
contracts into a single vertex of the new plane map. -/
theorem cluster (hc : (G.induce A).Connected) {i j : I} (hi : D.tail i ∈ A)
    (hj : D.tail j ∈ A) : D.place R i = D.place R j := by
  obtain ⟨q⟩ := hc ⟨D.tail i, hi⟩ ⟨D.tail j, hj⟩
  exact p.transport joined q rfl rfl

#print axioms fill
#print axioms transport
#print axioms cluster

end GNRS.Vortex.FlagMap.Plane
