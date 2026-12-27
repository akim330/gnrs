import Proofs.Combinatorics.GNRSVortexDivide

/-!
# A loop cannot separate two links to one other component

At a vertex in a spherical complement, insert a loop. If the ends
at this vertex of two edges to the same other vertex were thereby
separated, both of these edges would subsequently merge classes.
This would violate the Euler bound for the three insertions using
the labels of the original components, with just the two involved
labels identified.
-/

noncomputable section
namespace GNRS.Vortex.FlagMap
open SimpleGraph

variable {W I : Type*} {G : SimpleGraph W} {D : FlagMap G I}
  {R : Set (Sym2 W)} {x y t : I}

/-- An edge whose endpoints are still separate is unused and
reduces the number of boundary classes by one. No assumption on
the surface is necessary. -/
lemma join_count [Finite I] (ne : D.place R (D.a y) ≠ D.place R y) :
    D.edge y ∉ R ∧ Nat.card (D.boundary R) =
      Nat.card (D.boundary (insert (D.edge y) R)) + 1 := by
  have out : D.edge y ∉ R := fun h => ne (D.place_a h)
  exact ⟨out, (D.insert_switch out).merge (by rw [D.mate_in (Set.mem_insert _ _)]; exact ne)⟩

namespace Plane

variable [Finite W] [Finite I] (p : D.Plane R)
include p

/-- Even if the first inserted edge is a loop, identifying its
vertex with the other vertex already gives a compatible labeling
for all three insertions. Thus three new edges require at least
one additional boundary component in total. -/
lemma three_count (gc : G.Connected)
    (hx : D.place R (D.a x) = D.place R x) (hy : D.place R y = D.place R x)
    (ht : D.place R t = D.place R x) (hyt : D.place R (D.a t) = D.place R (D.a y))
    (ne : D.place R (D.a y) ≠ D.place R x) (out : D.edge x ∉ R)
    (oy : D.edge y ∉ insert (D.edge x) R)
    (ot : D.edge t ∉ insert (D.edge y) (insert (D.edge x) R)) :
    Nat.card (D.boundary R) + 1 ≤ Nat.card (D.boundary
      (insert (D.edge t) (insert (D.edge y) (insert (D.edge x) R)))) := by
  obtain ⟨g, hg, size⟩ := recolor ne
  rw [(D.place_onto R).range_eq, Set.ncard_univ] at size
  have hy' : g (D.place R (D.a y)) = g (D.place R y) := hg.trans (congrArg g hy.symm)
  have ht' : g (D.place R (D.a t)) = g (D.place R t) :=
    (congrArg g hyt).trans (hg.trans (congrArg g ht.symm))
  have r := (((p.respects.map g).attach x (congrArg g hx)).attach y hy').attach t ht'
  have bound := D.euler_bound gc
    (Set.insert_subset (D.edge_mem t) (Set.insert_subset (D.edge_mem y)
      (Set.insert_subset (D.edge_mem x) p.inside))) r
  rw [Set.ncard_insert_of_notMem ot, Set.ncard_insert_of_notMem oy,
    Set.ncard_insert_of_notMem out] at bound
  have prev := p.euler
  omega

/-- The two links to the same other component must stay on the
same side of the inserted loop. -/
theorem links_together (gc : G.Connected)
    (hx : D.place R (D.a x) = D.place R x) (hy : D.place R y = D.place R x)
    (ht : D.place R t = D.place R x) (hyt : D.place R (D.a t) = D.place R (D.a y))
    (ne : D.place R (D.a y) ≠ D.place R x) (out : D.edge x ∉ R) :
    D.place (insert (D.edge x) R) y = D.place (insert (D.edge x) R) t := by
  by_contra sep
  let S := insert (D.edge x) R
  let U := insert (D.edge y) S
  have lab := p.respects.attach x hx
  have ny : D.place S (D.a y) ≠ D.place S y :=
    fun e => ne ((lab.same e).trans hy)
  have ty : D.place S t ≠ D.place S (D.a y) :=
    fun e => ne ((lab.same e.symm).trans ht)
  have nt : D.place S t ≠ D.place S (D.a t) :=
    fun e => ne (hyt.symm.trans ((lab.same e.symm).trans ht))
  obtain ⟨oy, cy⟩ := join_count ny
  have nt' : D.place U t ≠ D.place U (D.a t) :=
    (D.insert_switch oy).separate (Ne.symm sep)
      (by rw [D.mate_in (Set.mem_insert _ _)]; exact ty) nt
  obtain ⟨ot, ct⟩ := join_count nt'.symm
  have low := p.three_count gc hx hy ht hyt ne out oy ot
  have up := (D.insert_switch out).upper
  dsimp only [U, S] at cy ct
  omega

#print axioms join_count
#print axioms three_count
#print axioms links_together

end Plane
end GNRS.Vortex.FlagMap
