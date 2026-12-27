import Proofs.Combinatorics.GNRSColumnGeometryPortal

/-!
# Components of a radial superlevel set

These components use words in the original graph, with the threshold
imposed at every visited vertex. If the specified starting vertex is
below the threshold its component is empty.
-/

namespace GNRS.Column
open SimpleGraph Separation.Packing

variable {X : Type*}

/-- The superlevel component containing i, or the empty set if i is low. -/
def high (H : SimpleGraph X) (b : X → ℝ) (t : ℝ) (i : X) : Set X :=
  {j | Word H.Adj (fun k => t ≤ b k) i j}

namespace high
variable {H : SimpleGraph X} {b : X → ℝ} {s t : ℝ} {i j k : X}

/-- The word of length zero visits only its starting vertex. -/
theorem self (hi : t ≤ b i) : i ∈ high H b t i := ⟨hi, .refl⟩

/-- Every endpoint satisfies the threshold. -/
theorem level (hj : j ∈ high H b t i) : t ≤ b j :=
  Word.finish (E := H.Adj) (P := fun k => t ≤ b k) (x := i) (y := j) hj

/-- Append an edge to any high neighbor. -/
theorem closed (hj : j ∈ high H b t i) (e : H.Adj j k) (hk : t ≤ b k) :
    k ∈ high H b t i := ⟨hj.1, hj.2.tail ⟨level hj, e, hk⟩⟩

/-- Each prefix witnesses membership, so the whole word lifts to
the induced graph of the component. -/
theorem connected (hi : t ≤ b i) : (H.induce (high H b t i)).Connected := by
  refine (connected_iff_exists_forall_reachable _).mpr ⟨⟨i,self hi⟩,?_⟩
  rintro ⟨j, _, path⟩
  induction path with
  | refl => exact .rfl
  | @tail u v p e ih =>
    exact ih.trans (show (H.induce (high H b t i)).Adj ⟨u, hi, p⟩
      ⟨v, hi, p.tail e⟩ from e.2.1).reachable

/-- Changing the start within the component leaves it unchanged.
The reverse path is obtained by prepending each reversed edge. -/
theorem eq (hj : j ∈ high H b t i) : high H b t i = high H b t j := by
  have back : i ∈ high H b t j := by
    obtain ⟨hi,p⟩ := hj
    induction p with
    | refl => exact self hi
    | tail _ e ih => exact ⟨e.2.2, ih.2.head ⟨e.2.2, e.2.1.symm, e.1⟩⟩
  exact Set.ext fun _ => ⟨fun h => ⟨back.1, back.2.trans h.2⟩,
    fun h => ⟨hj.1, hj.2.trans h.2⟩⟩

/-- The same word works at every lower threshold. -/
theorem mono (le : s ≤ t) (hj : j ∈ high H b t i) : j ∈ high H b s i :=
  ⟨le.trans hj.1, Relation.ReflTransGen.mono
    (fun _ _ e => ⟨le.trans e.1, e.2.1, le.trans e.2.2⟩) _ _ hj.2⟩

#print axioms self
#print axioms level
#print axioms closed
#print axioms connected
#print axioms eq
#print axioms mono

end high
end GNRS.Column
