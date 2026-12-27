module

public import Proofs.Combinatorics.GNRSAugmentBasic
public import Proofs.Combinatorics.GNRSAugmentSide
public import Proofs.Combinatorics.GNRSEarRoutes

/-!
# Returning the rerouted endpoints to the rim

The pairs supplied by the diverse linkage argument have endpoints in
the image of the rim and satisfy the two distance bounds on the kept
columns. Their disjointness from the kept reserves rules out any
coincidence with a retained chord endpoint. This is precisely where the
restricted Boolean distance may be read as the circular separation
distance. No assertion about endpoints of discarded chords is needed.
-/

@[expose] public section

namespace GNRS.Augment
open SimpleGraph Bend

variable {V I : Type*} {n l : ℕ} {G : SimpleGraph V} {S : Set V}
    {P : Family n} {U : Bend.Chord n → Set V} {f : Fin n → V}
    {D : I → Set V} {a b : I → V}

/-- Realize the two distance inequalities for an indexed family in
the exact order of the rim. The major endpoints form the list `u`. -/
theorem output (inj : Function.Injective f) (K : Finset ↥P)
    (old : Ear.Routes G S f (K.image Subtype.val) U)
    (new : Pairs G (Set.range f) D a b)
    (mixed : ∀ p ∈ K.image Subtype.val, ∀ i, Disjoint (U p) (D i))
    (pm : Matching P) (hl : 1 ≤ l)
    (long : ∀ i, l ≤ d (bit P f) K (a i) (b i))
    (far : Pairwise fun i j => l ≤ d (bit P f) K (a i) (a j)) :
    ∃ (u v : I → Fin n), a = f ∘ u ∧ b = f ∘ v ∧ (∀ i, u i ≠ v i) ∧
      (Pairwise fun i j => Disjoint ({u i,v i} : Bend.Chord n) {u j,v j}) ∧
      (∀ i, ¬ Marked (K.image Subtype.val) (u i) ∧ ¬ Marked (K.image Subtype.val) (v i)) ∧
      (∀ i, l ≤ leapDistance (K.image Subtype.val) (u i) (v i)) ∧
      Pairwise fun i j => l ≤ leapDistance (K.image Subtype.val) (u i) (u j) := by
  choose u hu using fun i => show ∃ z, f z = a i from new.major_in i
  choose v hv using fun i => show ∃ z, f z = b i from new.minor_in i
  have left (i : I) : f (u i) ∈ D i := (hu i).symm ▸ new.major_mem i
  have right (i : I) : f (v i) ∈ D i := (hv i).symm ▸ new.minor_mem i
  have mem (i : I) {z : Fin n} (hz : z ∈ ({u i,v i} : Bend.Chord n)) : f z ∈ D i := by
    rw [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact left i
    exact right i
  -- A retained mark would place the corresponding vertex in two
  -- disjoint reserves, regardless of any discarded marks there.
  have free (i : I) {z : Fin n} (hz : f z ∈ D i) : ¬ Marked (K.image Subtype.val) z := by
    rintro ⟨p,hp,h⟩
    exact Set.disjoint_left.mp (mixed p hp i) (((old.route p hp).ends z).mpr h) hz
  refine ⟨u,v,funext (fun i => (hu i).symm),funext (fun i => (hv i).symm),?_,?_,
    fun i => ⟨free i (left i),free i (right i)⟩,?_,?_⟩
  · intro i same
    have zero : d (bit P f) K (a i) (b i) = 0 := by
      rw [← hu i,← hv i,same]
      exact d_zero_iff.mpr rfl
    exact (Nat.ne_of_gt (hl.trans (long i))) zero
  · intro i j ne
    exact Finset.disjoint_left.mpr fun _ hi hj =>
      Set.disjoint_left.mp (new.disjoint ne) (mem i hi) (mem j hj)
  · intro i
    rw [← distance_sub pm inj K _ _ (free i (left i)) (free i (right i)),hu,hv]
    exact long i
  · intro i j ne
    rw [← distance_sub pm inj K _ _ (free i (left i)) (free j (left j)),hu,hu]
    exact far ne

end GNRS.Augment
