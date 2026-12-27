import Proofs.Combinatorics.GNRSRealSubdivision
import Proofs.Combinatorics.GNRSRealWitness

/-!
# Simultaneous finite refinement for the successful tests

Choose a geometric start for each success before refining. Mark these
finitely many points in addition to the original vertices, the root,
the demand centers and the entire prescribed test mesh. On every
further finite refinement one obtains simple paths from these starts
that obey (3) throughout, even on the open edges. No success needs to be
retested in the new mesh.

The final conclusion gives the connectivity statement used for the
shifted exterior in §8 of `Research/GNRSChangingLengths.md`.
-/

noncomputable section
namespace GNRS.Trace.Tight
open SimpleGraph WitnessTransfer

variable {V : Type*} {G : SimpleGraph V} (T : Tight G) [Fintype V]
  {o x : T.Point} {u : T.Point → ℝ} {a R budget : ℝ}

/-- A start chosen independently of the refinement. The actual vertex
path may depend on the refinement. The ambient metric and the probe are
the same throughout. -/
theorem witness_start (ha : 0 ≤ a) (hw : Witness o x u a R budget) :
    ∃ y ∈ exterior o x R, ∀ S : Finset T.Point, (∀ v, T.network.pt v ∈ S) →
      ∀ v w : S, v.val = y → w.val = x →
        ∃ p : (T.subdivision S).Walk v w, p.IsPath ∧
          (T.subnetwork S).SuffixBound p u a budget := by
  obtain ⟨s, t, hst, P, hP, hs, ht, hdef⟩ := hw
  refine ⟨P s, hs, ?_⟩
  intro S hv v w he hx
  rw [← hx] at ht hdef
  exact (T.subnetwork S).read_test (T.sub_geodesic S hv) T.lipschitz
    ha hst hP he.symm ht hdef

/-- One finite vertex set works for every successful test in an arbitrary
finite family. Neither the family nor its set of successes need be nonempty.
The original tests continue to use their original partitions. -/
theorem refine_witnesses {ι : Type*} [Finite ι] (W : Finset T.Point)
    (o : T.Point) (x : ι → T.Point) (u : ι → T.Point → ℝ) (a : ℝ)
    (R budget : ι → ℝ) (ha : 0 ≤ a) :
    ∃ S : Finset T.Point, W ⊆ S ∧ (∀ v, T.network.pt v ∈ S) ∧ o ∈ S ∧
      (∀ i, x i ∈ S) ∧
      ∀ i, Witness o (x i) (u i) a (R i) (budget i) →
        ∃ y ∈ S, y ∈ exterior o (x i) (R i) ∧
          ∀ M : Finset T.Point, S ⊆ M →
            ∀ (root v w : M), root.val = o → v.val = y → w.val = x i →
              (∀ (z : T.Point) (r : ℝ), r + dist z (x i) ≤ R i →
                (T.subnetwork M).Outside root v z r) ∧
              ∃ p : (T.subdivision M).Walk v w, p.IsPath ∧
                (T.subnetwork M).SuffixBound p (u i) a (budget i) := by
  classical
  let I := {i : ι // Witness o (x i) (u i) a (R i) (budget i)}
  choose y hy path using fun i : I => T.witness_start ha i.property
  let S₀ := (Set.finite_range T.network.pt).toFinset
  let X₀ := (Set.finite_range x).toFinset
  let Y₀ := (Set.finite_range y).toFinset
  let S := insert o (W ∪ S₀ ∪ X₀ ∪ Y₀)
  have hv : ∀ v, T.network.pt v ∈ S := by
    intro v
    have hv₀ : T.network.pt v ∈ S₀ := (Set.Finite.mem_toFinset _).mpr ⟨v, rfl⟩
    simp only [S, Finset.mem_insert, Finset.mem_union, hv₀, or_true, true_or]
  refine ⟨S, ?_, hv, Finset.mem_insert_self .., ?_, ?_⟩
  · intro p hp
    simp only [S, Finset.mem_insert, Finset.mem_union, hp, true_or, or_true]
  · intro i
    have hx : x i ∈ X₀ := (Set.Finite.mem_toFinset _).mpr ⟨i, rfl⟩
    simp only [S, Finset.mem_insert, Finset.mem_union, hx, or_true, true_or]
  · intro i hi
    let j : I := ⟨i, hi⟩
    have hy₀ : y j ∈ Y₀ := (Set.Finite.mem_toFinset _).mpr ⟨j, rfl⟩
    have hyS : y j ∈ S := Finset.mem_insert_of_mem (Finset.mem_union_right _ hy₀)
    refine ⟨y j, hyS, hy j, ?_⟩
    intro M hM root v w hr he hx
    have hv' := fun v => hM (hv v)
    refine ⟨?_, path j M hv' v w he hx⟩
    intro z r hshift
    apply (T.subnetwork M).exterior_outside (T.sub_geodesic M hv') _ hshift
    change v.val ∈ exterior root.val (x i) (R i)
    rw [he, hr]
    exact hy j

#print axioms witness_start
#print axioms refine_witnesses

end GNRS.Trace.Tight
