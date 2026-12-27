import Proofs.Combinatorics.GNRSFlagPlane
import Proofs.Combinatorics.GNRSVortexPrunedCount

/-!
# Recognizing the single retained boundary after pruning

Use one label for the whole retained set K and a distinct label for
each vertex outside it. Each nonempty label needs its own boundary
component. Deleting one edge per discarded vertex permits at most
one new component per discarded vertex. Thus equality of places is
exactly equality of labels, and the spherical Euler count persists.
-/

noncomputable section
open scoped Classical
namespace GNRS.Vortex.FlagMap
open SimpleGraph

variable {W I : Type*} {G : SimpleGraph W} (D : FlagMap G I)
  {K : Set W} {R S : Set (Sym2 W)}

/-- The common label on K is none. Outside K retain the identity
of the vertex. -/
def piece (K : Set W) (v : W) : Option ↥(Kᶜ) :=
  if h : v ∈ K then none else some ⟨v, h⟩

lemma piece_eq (K : Set W) (u v : W) :
    piece K u = piece K v ↔ u = v ∨ u ∈ K ∧ v ∈ K := by
  by_cases hu : u ∈ K <;> by_cases hv : v ∈ K
  · simp [piece, hu, hv]
  · simp [piece, hu, hv, show u ≠ v from fun e => hv (e ▸ hu)]
  · simp [piece, hu, hv, show u ≠ v from fun e => hu (e.symm ▸ hv)]
  · simp [piece, hu, hv]

lemma piece_onto (hk : K.Nonempty) : Function.Surjective (piece K) := by
  rintro (_ | x)
  · obtain ⟨x, hx⟩ := hk
    exact ⟨x, dite_eq_left hx⟩
  · exact ⟨x, dite_eq_right x.property⟩

lemma piece_count [Finite W] (K : Set W) : Nat.card (Option ↥(Kᶜ)) = Kᶜ.ncard + 1 := by
  let := Fintype.ofFinite ↥(Kᶜ)
  change Nat.card (Option ↥(Kᶜ)) = Nat.card ↥(Kᶜ) + 1
  rw [Nat.card_eq_fintype_card, Fintype.card_option, Nat.card_eq_fintype_card]

/-- One flag certifies a nontrivial edge. By connectedness, even
vertices not incident to this edge then have some incident flag. -/
lemma tail_surjective [Nonempty I] (gc : G.Connected) : Function.Surjective D.tail := by
  obtain ⟨i⟩ := ‹Nonempty I›
  intro v
  by_cases hv : v = D.tail i
  · exact ⟨i, hv.symm⟩
  obtain ⟨u, e⟩ := (gc v (D.tail i)).nonempty_neighborSet_left hv
  obtain ⟨j, hj, _⟩ := D.onto v u e
  exact ⟨j, hj⟩

/-- Each retained edge has both endpoints labeled by none. -/
lemma piece_respects (kept : ∀ u v, s(u, v) ∈ R → u ∈ K ∧ v ∈ K) :
    D.Respects R (piece K ∘ D.tail) where
  corner i := congrArg (piece K) (D.tail_c i)
  vertex i := congrArg (piece K) (D.tail_b i)
  side _ h := (piece_eq _ _ _).mpr (.inr (kept _ _ h).symm)

variable [Finite I] [Nonempty I] [Finite W]

/-- Taking away one edge per discarded vertex preserves the
spherical complement, while the common label recognizes all flags
in the hub. The hypotheses use only the original single boundary
count and that every surviving edge stays inside K. -/
theorem preserve (gc : G.Connected) (hk : K.Nonempty) (sub : R ⊆ S) (inside : S ⊆ G.edgeSet)
    (kept : ∀ u v, s(u, v) ∈ R → u ∈ K ∧ v ∈ K)
    (prune : Kᶜ.ncard + R.ncard = S.ncard) (single : Nat.card (D.boundary S) = 1)
    (euler : Nat.card (D.faces ∅) + S.ncard = G.edgeSet.ncard + 1) :
    D.Plane R ∧ ∀ i j, D.place R i = D.place R j ↔
      D.tail i = D.tail j ∨ D.tail i ∈ K ∧ D.tail j ∈ K := by
  have r := D.piece_respects kept
  have onto := (piece_onto hk).comp (D.tail_surjective gc)
  have lo := D.read_le onto r.stable r.corner
  have hi : Nat.card (D.boundary R) ≤ Nat.card (Option ↥(Kᶜ)) := by
    have h := (D.compare sub inside).2
    rw [piece_count]
    omega
  have eq (i j : I) : D.place R i = D.place R j ↔
      D.tail i = D.tail j ∨ D.tail i ∈ K ∧ D.tail j ∈ K :=
    (D.read_exact onto r.stable r.corner hi).trans (piece_eq _ _ _)
  refine ⟨⟨sub.trans inside, fun i => (eq _ _).mpr (.inl (D.tail_b i)), ?_⟩, eq⟩
  rw [piece_count] at hi lo
  omega

#print axioms piece_eq
#print axioms piece_onto
#print axioms piece_count
#print axioms tail_surjective
#print axioms piece_respects
#print axioms preserve

end GNRS.Vortex.FlagMap
