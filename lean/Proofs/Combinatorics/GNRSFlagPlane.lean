import Proofs.Combinatorics.GNRSFlagEuler

/-!
# Leaving a planar complement

After cutting, a vertex of the complementary graph is one boundary
component of the selected edges. This includes a single vertex for
the cut graph. To contract a complementary edge between two distinct
vertices, include it among the selected edges. The switch rule
merges exactly the two vertices and preserves the Euler identity.
-/

noncomputable section
open scoped Classical
namespace GNRS.Vortex.FlagMap

variable {W I L : Type*} {G : SimpleGraph W} (D : FlagMap G I)
  {R S : Set (Sym2 W)} {i j : I}

/-- The chosen edges have one boundary component per connected
piece and the remaining map satisfies the spherical Euler identity.
The local condition is that switching side at a vertex always keeps
the boundary component. No minor exclusions are part of the data. -/
structure Plane (R : Set (Sym2 W)) : Prop where
  inside : R ⊆ G.edgeSet
  vertex : ∀ i, D.place R (D.b i) = D.place R i
  euler : Nat.card (D.faces ∅) + R.ncard + Nat.card (D.boundary R) =
    G.edgeSet.ncard + 2

/-- Flags based at the same original vertex agree under every
labeling invariant at corners and across edges at the vertex. -/
theorem Respects.tail_eq {f : I → L} {D : FlagMap G I} (r : D.Respects R f)
    (eq : D.tail i = D.tail j) : f i = f j := by
  have h := (D.vertex _ _).mp eq
  clear eq
  induction h with
  | rel i j h =>
    rcases h with rfl | rfl
    · exact (r.vertex _).symm
    · exact (r.corner _).symm
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ hl hr => exact hl.trans hr

namespace Plane
variable {D} (p : D.Plane R)
include p

lemma respects : D.Respects R (D.place R) :=
  ⟨D.place_c R,p.vertex,fun _ h => D.place_a h⟩

lemma based (h : D.tail i = D.tail j) : D.place R i = D.place R j :=
  p.respects.tail_eq h

/-- An unused edge with ends in different pieces always joins them. -/
lemma join (ne : D.place R (D.a i) ≠ D.place R i) :
    D.Switch R (insert (D.edge i) R) i ∧
      D.place R (D.mate (insert (D.edge i) R) i) ≠ D.place R i := by
  have out : D.edge i ∉ R := fun h => ne (p.respects.side _ h)
  exact ⟨D.insert_switch out, by rw [D.mate_in (Set.mem_insert _ _)]; exact ne⟩

variable [Finite I]

/-- Old components are preserved as subsets during contraction. -/
lemma coarser (ne : D.place R (D.a i) ≠ D.place R i) {u v : I}
    (same : D.place R u = D.place R v) :
    D.place (insert (D.edge i) R) u = D.place (insert (D.edge i) R) v :=
  D.place_constant _ ((p.join ne).1.preserves (p.join ne).2) (D.place_c _) same

variable [Finite W]

/-- Edge contraction preserves both local incidence and the exact
Euler count. -/
theorem contract (ne : D.place R (D.a i) ≠ D.place R i) :
    D.Plane (insert (D.edge i) R) := by
  refine ⟨Set.insert_subset (D.edge_mem i) p.inside,fun x => p.coarser ne (p.vertex x),?_⟩
  have h := (p.join ne).1.merge (p.join ne).2
  have e := p.euler
  rw [Set.ncard_insert_of_notMem (show D.edge i ∉ R from fun h => ne (D.place_a h))]
  omega

/-- Contract as many edges respecting a prescribed coloring as
possible. At the end each like-colored edge has its endpoints in
the same component. The original components have only merged. -/
theorem collapse {f : I → L} (r : D.Respects R f) :
    ∃ S, R ⊆ S ∧ D.Plane S ∧ D.Respects S f ∧
      (∀ i j, D.place R i = D.place R j → D.place S i = D.place S j) ∧
      (∀ i, f (D.a i) = f i → D.place S (D.a i) = D.place S i) := by
  generalize eq : Nat.card (D.boundary R) = n
  induction n using Nat.strong_induction_on generalizing R with
  | ind n ih =>
    by_cases done : ∀ i, f (D.a i) = f i → D.place R (D.a i) = D.place R i
    · exact ⟨R,Set.Subset.rfl,p,r,fun _ _ h => h,done⟩
    push Not at done
    obtain ⟨i,same,ne⟩ := done
    have h := (p.join ne).1.merge (p.join ne).2
    have lt : Nat.card (D.boundary (insert (D.edge i) R)) < n := by omega
    obtain ⟨S,sub,w,q,c,last⟩ := ih _ lt (p.contract ne) (r.attach i same) rfl
    exact ⟨S,(Set.subset_insert _ _).trans sub,w,q,fun x y e => c x y (p.coarser ne e),last⟩

end Plane

#print axioms Plane
#print axioms Respects.tail_eq
#print axioms Plane.respects
#print axioms Plane.based
#print axioms Plane.join
#print axioms Plane.coarser
#print axioms Plane.contract
#print axioms Plane.collapse

end GNRS.Vortex.FlagMap
