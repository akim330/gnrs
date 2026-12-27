import Proofs.Combinatorics.GNRSDepthCorners

/-!
# Simultaneously nested minimum separations

Choose a minimum-order separation and then minimize the number
of vertices on its closed left side. For two nested demands the
two corners are feasible at their respective demands. Equality
in the order sum forces each corner to be optimal. The tie break
therefore forces containment of both closed sides.
-/

noncomputable section
open scoped Classical
namespace GNRS.Depth
open SimpleGraph Grid

universe u
variable {V : Type u} {G : SimpleGraph V} {A B C D S T X Y : Set V}
  {n k t r : ℕ} {rim : Fin n → V}


/-- Keep a prescribed set on each closed side. -/
structure Fits (G : SimpleGraph V) (S T A B : Set V) : Prop where
  sep : Separation G A B
  left : S ⊆ A
  right : T ⊆ B

/-- First minimize the order, then the size of the left side. -/
structure Least (G : SimpleGraph V) (S T A B : Set V) : Prop extends Fits G S T A B where
  order : ∀ C D, Fits G S T C D → (A ∩ B).ncard ≤ (C ∩ D).ncard
  size : ∀ C D, Fits G S T C D → (C ∩ D).ncard = (A ∩ B).ncard → A.ncard ≤ C.ncard

variable [Finite V]

theorem least (G : SimpleGraph V) (S T : Set V) : ∃ A B, Least G S T A B := by
  let all : Set (Set V × Set V) := {p | Fits G S T p.1 p.2}
  have ne : all.Nonempty := by
    refine ⟨(Set.univ,Set.univ),⟨Set.union_univ _,?_⟩,Set.subset_univ _,Set.subset_univ _⟩
    intro x hx
    exact (hx.2 hx.1).elim
  obtain ⟨p,hp,minimum⟩ := Set.exists_min_image all (fun p => (p.1 ∩ p.2).ncard) (Set.toFinite _) ne
  let best := {q ∈ all | (q.1 ∩ q.2).ncard = (p.1 ∩ p.2).ncard}
  obtain ⟨q,hq,small⟩ := Set.exists_min_image best (fun q => q.1.ncard) (Set.toFinite _)
    ⟨p,hp,rfl⟩
  exact ⟨q.1,q.2,hq.1,
    fun C D fit => hq.2.trans_le (minimum (C,D) fit),
    fun C D fit eq => small (C,D) ⟨fit,eq.trans hq.2⟩⟩

/-- The demands may overlap. Their monotonicity suffices. -/
theorem Least.nested (h : Least G S T A B) (g : Least G X Y C D)
    (left : S ⊆ X) (right : Y ⊆ T) : A ⊆ C ∧ D ⊆ B := by
  have early : Fits G S T (A ∩ C) (B ∪ D) :=
    ⟨corner h.sep g.sep,Set.subset_inter h.left (left.trans g.left),
      h.right.trans Set.subset_union_left⟩
  have late : Fits G X Y (A ∪ C) (B ∩ D) :=
    ⟨opposite h.sep g.sep,g.left.trans Set.subset_union_right,
      Set.subset_inter (right.trans h.right) g.right⟩
  have eq : ((A ∩ C) ∩ (B ∪ D)).ncard = (A ∩ B).ncard := by
    have a := h.order _ _ early
    have b := g.order _ _ late
    have total := balance h.sep g.sep
    omega
  have ac : A ∩ C = A := Set.eq_of_subset_of_ncard_le Set.inter_subset_left (h.size _ _ early eq)
  have bd : B = B ∪ D := by
    apply Set.eq_of_subset_of_ncard_le Set.subset_union_left
    have orig := sides h.sep
    have new := sides early.sep
    rw [eq,ac] at new
    omega
  exact ⟨ac.symm.subset.trans Set.inter_subset_right, Set.subset_union_right.trans bd.symm.subset⟩

#print axioms Fits
#print axioms Least
#print axioms least
#print axioms Least.nested

end GNRS.Depth
