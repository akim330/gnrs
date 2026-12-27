import Proofs.Combinatorics.GNRSVortexTwoLinks
import Proofs.Combinatorics.GNRSVortexAlternating

/-!
# Alternating spokes to two other components are impossible

Use the cyclic order of a hub before contractions. Assume the
contractions preserve its matching steps and that all flags on the
hub still belong together. If the four spoke ends alternate between
two other distinct vertices, contract the third spoke and insert
the first as a loop. The order forces the second and fourth spokes
onto opposite sides, contrary to the two-link Euler estimate.
-/

noncomputable section
namespace GNRS.Vortex.FlagMap.Plane
open SimpleGraph

variable {W I : Type*} {G : SimpleGraph W} [Finite I] {D : FlagMap G I}
  {R S : Set (Sym2 W)} {i o x y z t : I}
  (p : D.Plane S) (sub : R ⊆ S)
  (whole : ∀ i, D.place R i = D.place R o → D.place S i = D.place S o)

include p sub whole

/-- A slot of the hub incident with a genuine outgoing link cannot
share its primal edge with another slot of the same hub. -/
lemma distinct_edge (hi : D.place R i = D.place R o) (hx : D.place R x = D.place R o)
    (ne : D.slot R o i ≠ D.slot R o x) (link : D.place S (D.a x) ≠ D.place S x) :
    D.edge i ≠ D.edge x := by
  have out : D.edge x ∉ R := fun h => link (D.place_a (sub h))
  have same := (whole _ hi).trans (whole _ hx).symm
  intro e
  rcases D.same_edge e.symm with rfl | rfl | rfl | rfl
  · exact ne rfl
  · exact ne ((D.slot_eq hi hx).mpr (.inr (D.mate_out out).symm))
  · exact link same
  · exact link ((p.vertex _).symm.trans same)

variable [Finite W]

/-- No two disjoint contractions off the hub can produce
alternating links on a spherical complement. -/
theorem no_interlace (gc : G.Connected)
    (matching : ∀ i, D.place R i = D.place R o → D.mate R i = D.mate S i)
    (hx : D.place R x = D.place R o) (hy : D.place R y = D.place R o)
    (hz : D.place R z = D.place R o) (ht : D.place R t = D.place R o)
    (hxy : D.slot R o x < D.slot R o y) (hyz : D.slot R o y < D.slot R o z)
    (hzt : D.slot R o z < D.slot R o t)
    (ax : D.place S (D.a x) = D.place S (D.a z))
    (by' : D.place S (D.a t) = D.place S (D.a y))
    (az : D.place S (D.a z) ≠ D.place S z)
    (byx : D.place S (D.a y) ≠ D.place S x)
    (diff : D.place S (D.a y) ≠ D.place S (D.a z)) : False := by
  let H := insert (D.edge z) S
  let U := insert (D.edge x) H
  have q : D.Plane H := p.contract az
  have sx := whole _ hx
  have sz := whole _ hz
  have link : D.place S (D.a x) ≠ D.place S x :=
    fun e => az (ax.symm.trans (e.trans (sx.trans sz.symm)))
  have out : D.edge x ∉ H := by
    rintro (e | e)
    · exact p.distinct_edge sub whole hx hz (hxy.trans hyz).ne az e
    · exact link (D.place_a e)
  have loop : D.place H (D.a x) = D.place H x := by
    have inserted : D.place H (D.a z) = D.place H z := D.place_a (Set.mem_insert _ _)
    exact (p.coarser az ax).trans (inserted.trans (p.coarser az (sz.trans sx.symm)))
  have other : D.place H (D.a y) ≠ D.place H x :=
    (p.join az).1.separate
      (fun e => byx (e.trans (sz.trans sx.symm)))
      (by rw [D.mate_in (Set.mem_insert _ _)]; exact diff) byx
  have together : D.place U y = D.place U t :=
    q.links_together gc loop (p.coarser az ((whole _ hy).trans sx.symm))
      (p.coarser az ((whole _ ht).trans sx.symm)) (p.coarser az by') other out
  have change : D.place U x ≠ D.place U (D.mate R x) := by
    have e : D.edge x ∉ R := fun h => link (D.place_a (sub h))
    rw [D.mate_out e]
    exact q.divide gc out loop.symm
  apply D.alternating hx hy hz ht hxy hyz hzt (D.place_c U) _ change together
  intro i hi ix iz
  have ex := p.distinct_edge sub whole hi hx ix link
  have ez := p.distinct_edge sub whole hi hz iz az
  rw [matching i hi, (p.join az).1.fixed ez, (D.insert_switch out).fixed ex]
  exact D.place_mate _ _

#print axioms distinct_edge
#print axioms no_interlace

end GNRS.Vortex.FlagMap.Plane
