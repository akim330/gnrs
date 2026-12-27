import Proofs.Combinatorics.GNRSDiscFlat
import Proofs.Combinatorics.GNRSDiscGlue

/-!
# Polygonal disk embeddings from the two disjoint paths theorem

For at least three prescribed distinct vertices we get a genuine
polygonal patch. At smaller perimeters the recursive certificate
GNRS.Flat.NoCross.cuts still applies. Compression is unnecessary when
every nonempty off-rim set has four or more neighbors.
-/

noncomputable section
namespace GNRS
open SimpleGraph Disc List

variable {V : Type*} [Finite V] {G : SimpleGraph V} {D : Set V}
  {p : ℕ} {f : Fin p → V} {L : List V}

theorem Disc.Frame.patch (h : Frame G D L) (long : 3 ≤ L.length) :
    ∃ F, Patch G D L F :=
  h.cuts.patch long

theorem Flat.NoCross.embedded (h : Flat.NoCross G D f) (inj : Function.Injective f)
    (inside : ∀ i, f i ∈ D) (long : 3 ≤ p) (robust : Robust G D (Set.range f)) :
    ∃ F, Patch G D (List.ofFn f) F := by
  have eq : nodes (List.ofFn f) = Set.range f := by ext; simp [Set.mem_range]
  have q : Frame G D (List.ofFn f) := by
    refine ⟨List.nodup_ofFn.mpr inj,?_,h.clear,by rwa [eq]⟩
    rw [eq]
    rintro _ ⟨i,rfl⟩
    exact inside i
  exact q.patch (by simpa using long)

theorem Flat.NoCross.patch (h : Flat.NoCross G D f) (inj : Function.Injective f)
    (inside : ∀ i, f i ∈ D) (long : 3 ≤ p) :
    ∃ K, Set.range f ⊆ K ∧ K ⊆ D ∧ Small G D K ∧
      ∃ F, Patch (torso G (D \ K)) K (List.ofFn f) F := by
  obtain ⟨K,r,s,small,d⟩ := h.cuts inj inside
  exact ⟨K,r,s,small,d.patch (by simpa using long)⟩

#print axioms Disc.Frame.patch
#print axioms Flat.NoCross.embedded
#print axioms Flat.NoCross.patch
end GNRS
