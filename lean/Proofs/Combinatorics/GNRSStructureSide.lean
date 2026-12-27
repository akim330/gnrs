import Proofs.Combinatorics.GNRSStructureLift
import Proofs.Combinatorics.GNRSFlatTarget

/-!
# Central pieces from the large side of a grid

A local surface theorem can leave components of arbitrary size
outside its center. What matters is that none of these components
can contain an entire cross of the controlled grid. A low-order
separation around a discarded component then has the small side
there. This gives the bound on the number of prescribed vertices
we will have to add to any one adhesion.
-/

noncomputable section
namespace GNRS.Structure
open SimpleGraph

universe u
variable {V : Type u} {G H F : SimpleGraph V} {B X C : Set V}
  {q a g p w r n : ℕ}

/-- The separation isolating a component of the graph outside a
bag has order exactly the number of adjacent bag vertices. -/
lemma Flap.separation (c : Flap G Set.univ B C) :
    Grid.Separation G Cᶜ (C ∪ rim G B C) ∧ Cᶜ ∩ (C ∪ rim G B C) = rim G B C := by
  classical
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [← Set.union_assoc,Set.compl_union_self,Set.univ_union]
  · intro x hx y hy e
    have m : y ∈ C := not_not.mp hy.2
    exact hx.2 (c.exit m (Set.mem_univ _) e.symm)
  ext x
  exact ⟨fun h => h.2.resolve_left h.1,
    fun m => ⟨fun h => (c.sub h).2 m.1,Or.inr m⟩⟩

/-- A chosen vertex set hits every full cross of a cylindrical or
ordinary grid minor. Only one intersection per cross is needed. -/
def Hits (M : Grid.Model F n) (B : Set V) : Prop :=
  ∀ i j, ∃ t, (M.branch (i,t) ∩ B).Nonempty ∨ (M.branch (t,j) ∩ B).Nonempty

lemma Hits.mono {M : Grid.Model F n} {D : Set V} (h : Hits M B) (sub : B ⊆ D) :
    Hits M D := by
  intro i j
  obtain ⟨t,e⟩ := h i j
  exact ⟨t,e.imp (·.mono (Set.inter_subset_inter_right _ sub))
    (·.mono (Set.inter_subset_inter_right _ sub))⟩

variable [Finite V]

/-- The rim and the number of prescribed vertices in a discarded
component satisfy the *same* bound, irrespective of its size. -/
theorem Flap.few {M : Grid.Model F n} (c : Flap G Set.univ B C)
    (linked : Grid.WellLinked G X) (track : Flat.Tracks G M X r) (hit : Hits M B)
    (order : (rim G B C).ncard < r) (size : 2*r ≤ X.ncard) :
    (X ∩ C).ncard ≤ (rim G B C).ncard := by
  obtain ⟨sep,eq⟩ := c.separation
  have h := linked _ _ sep (by rw [eq]; omega)
  rcases h with low | low
  · obtain ⟨i,j,row,col⟩ := track _ _ sep (by rwa [eq]) low
    obtain ⟨t,⟨x,m,b⟩ | ⟨x,m,b⟩⟩ := hit i j
    · exact ((c.sub (not_not.mp (row t m).2)).2 b).elim
    exact ((c.sub (not_not.mp (col t m).2)).2 b).elim
  rw [eq] at low
  exact (Set.ncard_le_ncard (Set.inter_subset_inter_right _ Set.subset_union_left)).trans low

/-- A central piece meeting the crosses and carrying its actual
edges supplies the local condition used in the recursion. -/
theorem local_of_hits {M : Grid.Model F n}
    (linked : Grid.WellLinked G X) (track : Flat.Tracks G M X r) (hit : Hits M B)
    (order : q < r) (size : 2*r ≤ X.ncard)
    (good : Admissible a g p w B H)
    (covers : ∀ x ∈ B, ∀ y ∈ B, G.Adj x y → H.Adj x y)
    (joins : ∀ C, Flap G Set.univ B C → H.IsClique (rim G B C) ∧ (rim G B C).ncard ≤ q) :
    LocalPiece G Set.univ X q a g p w B H := by
  refine ⟨Set.subset_univ _,covers,good,?_⟩
  intro C c
  obtain ⟨clique,bound⟩ := joins C c
  exact ⟨clique,bound,(c.few linked track hit (bound.trans_lt order) size).trans bound⟩

#print axioms Flap.separation
#print axioms Hits
#print axioms Hits.mono
#print axioms Flap.few
#print axioms local_of_hits

end GNRS.Structure
