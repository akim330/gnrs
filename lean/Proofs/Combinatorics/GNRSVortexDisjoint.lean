import Proofs.Combinatorics.GNRSVortexContractions

/-!
# Noncrossing connections off a common boundary component

Given two disjoint connected sets outside the hub, contract within
each of the two sets. No matching pair of the hub can be touched
by those contractions. Membership in either set is invariant under
the resulting boundary moves, so the two contracted vertices are
distinct from each other and from the hub. The alternating-link
obstruction then applies to the original order.
-/

noncomputable section
namespace GNRS.Vortex.FlagMap
open SimpleGraph

variable {W I : Type*} {G : SimpleGraph W} {D : FlagMap G I}
  {R S : Set (Sym2 W)} {K A B : Set W}

/-- All unordered pairs internal to one of A and B. Only pairs
realized by edges will be used. -/
def withinTwo (A B : Set W) : Set (Sym2 W) :=
  {e | (∀ x ∈ e, x ∈ A) ∨ (∀ x ∈ e, x ∈ B)}

lemma within_pair (u v : W) :
    s(u, v) ∈ withinTwo A B ↔ (u ∈ A ∧ v ∈ A) ∨ (u ∈ B ∧ v ∈ B) := by
  simp only [withinTwo, Set.mem_ofPred, Sym2.mem_iff, or_imp, forall_and, forall_eq]

/-- Labels are unchanged under all available moves when every
edge used by a contraction stays in one of the three parts. -/
lemma inside_respects
    (step : ∀ i, D.edge i ∈ S → (D.tail i ∈ K ∧ D.tail (D.a i) ∈ K) ∨
      (D.tail i ∈ A ∧ D.tail (D.a i) ∈ A) ∨ (D.tail i ∈ B ∧ D.tail (D.a i) ∈ B))
    (ka : Disjoint K A) (ab : Disjoint A B) :
    D.Respects S (fun i => D.tail i ∈ A) where
  corner i := by rw [D.tail_c]
  vertex i := by rw [D.tail_b]
  side i h := by
    apply propext
    rcases step i h with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact iff_of_false (Set.disjoint_left.mp ka hv) (Set.disjoint_left.mp ka hu)
    · exact iff_of_true hv hu
    · exact iff_of_false (Set.disjoint_left.mp ab.symm hv) (Set.disjoint_left.mp ab.symm hu)

namespace Plane

variable [Finite W] [Finite I] (p : D.Plane R) {o x y z t : I}
include p

/-- The cyclic order forbids disjoint connected sets receiving
alternating spokes. Edges already matched in R lie entirely in K.
The hub hypothesis is only needed in the forward direction. -/
theorem no_cross (gc : G.Connected)
    (ends : ∀ i, D.edge i ∈ R → D.tail i ∈ K)
    (hub : ∀ i, D.place R i = D.place R o → D.tail i ∈ K)
    (hx : D.place R x = D.place R o) (hy : D.place R y = D.place R o)
    (hz : D.place R z = D.place R o) (ht : D.place R t = D.place R o)
    (hxy : D.slot R o x < D.slot R o y) (hyz : D.slot R o y < D.slot R o z)
    (hzt : D.slot R o z < D.slot R o t)
    (ca : (G.induce A).Connected) (cb : (G.induce B).Connected)
    (ka : Disjoint K A) (kb : Disjoint K B) (ab : Disjoint A B)
    (ax : D.tail (D.a x) ∈ A) (az : D.tail (D.a z) ∈ A)
    (by' : D.tail (D.a y) ∈ B) (bt : D.tail (D.a t) ∈ B) : False := by
  obtain ⟨S, sub, hs, q, coarse, joined⟩ := p.fill (withinTwo A B)
  have step (i : I) (hi : D.edge i ∈ S) :
      (D.tail i ∈ K ∧ D.tail (D.a i) ∈ K) ∨
      (D.tail i ∈ A ∧ D.tail (D.a i) ∈ A) ∨ (D.tail i ∈ B ∧ D.tail (D.a i) ∈ B) := by
    rcases hs hi with e | e
    · exact .inl ⟨ends _ e, ends _ (by rwa [D.edge_a])⟩
    · exact .inr ((within_pair _ _).mp e)
  have ra := inside_respects step ka ab
  have rb := inside_respects (A := B) (B := A)
    (fun i hi => (step i hi).imp_right Or.symm) kb ab.symm
  have matching (i : I) (hi : D.place R i = D.place R o) : D.mate R i = D.mate S i := by
    by_cases e : D.edge i ∈ R
    · rw [D.mate_in e, D.mate_in (sub e)]
    have out : D.edge i ∉ S := by
      intro h
      rcases (within_pair _ _).mp ((hs h).resolve_left e) with h | h
      · exact Set.disjoint_left.mp ka (hub _ hi) h.1
      · exact Set.disjoint_left.mp kb (hub _ hi) h.1
    rw [D.mate_out e, D.mate_out out]
  apply q.no_interlace sub (fun _ h => coarse _ _ h) gc matching hx hy hz ht hxy hyz hzt
  · exact q.cluster (fun i u v => joined i ((within_pair _ _).mpr (.inl ⟨u, v⟩))) ca ax az
  · exact q.cluster (fun i u v => joined i ((within_pair _ _).mpr (.inr ⟨u, v⟩))) cb bt by'
  · exact fun e => Set.disjoint_left.mp ka (hub _ hz) ((ra.same e).mp az)
  · exact fun e => Set.disjoint_left.mp kb (hub _ hx) ((rb.same e).mp by')
  · exact fun e => Set.disjoint_left.mp ab az ((rb.same e).mp by')

#print axioms within_pair
#print axioms inside_respects
#print axioms no_cross

end Plane
end GNRS.Vortex.FlagMap
