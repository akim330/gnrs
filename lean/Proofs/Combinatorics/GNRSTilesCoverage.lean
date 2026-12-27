import Proofs.Combinatorics.GNRSTilesDivision

/-!
# Coverage and seam intersections of the three pieces

The first cut is the left flank of the surviving rectangle.
The second cut leaves that entire flank on its left, so the two
outer pieces are disjoint. In particular the central piece is
the unique one meeting both new cut paths.
-/

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph List Disc Set
open GNRS.Strip (Corners)

universe u
variable {V : Type u} {G H : SimpleGraph V}
  {L M N W U O X Y  : List V} {a b c x y z w : V}
  {S T D K F : Set V} {d : Corners V}
  {l r i j t : ℕ} {pin : Bool → ℕ → V} {bar : ℕ → Set V}

namespace Division
variable (E : Division G S d l r i j pin bar)

theorem joined : E.B ∪ E.C = E.first.B := E.second.split.cover

theorem cover : E.A ∪ E.B ∪ E.C = S := by
  rw [Set.union_assoc,E.joined]
  exact E.first.split.cover

theorem left_sub : E.A ⊆ S := E.first.split.left
theorem middle_sub : E.B ⊆ S := E.second.split.left.trans E.first.split.right
theorem right_sub : E.C ⊆ S := E.second.split.right.trans E.first.split.right

/-- The old left flank of the second rectangle is the reverse
of the first bar. None of it passes to the rightmost tile. -/
theorem left_only : Disjoint (nodes E.leftPath) E.C := by
  have h := E.second.before.mono_left E.second.site.left_flank
  change Disjoint (nodes (Depth.segment (pin false i) E.P.reverse (pin true i))) E.C at h
  rwa [← Depth.Strip.reverse,nodes_reverse] at h

theorem apart : Disjoint E.A E.C := by
  apply Set.disjoint_left.mpr
  intro v a c
  exact Set.disjoint_left.mp E.left_only
    (E.first.split.meet.subset ⟨a,E.second.split.right c⟩) c

theorem one : E.A ∩ E.B = nodes E.leftPath := by
  apply Set.Subset.antisymm
  · exact fun _ m => E.first.split.meet.subset ⟨m.1,E.second.split.left m.2⟩
  intro v h
  obtain ⟨a,m⟩ := E.first.split.meet.symm.subset h
  exact ⟨a,(E.joined.symm.subset m).resolve_right (Set.disjoint_left.mp E.left_only h)⟩

theorem two : E.B ∩ E.C = nodes E.rightPath := E.second.split.meet

theorem right_only : Disjoint (nodes E.rightPath) E.A :=
  E.apart.symm.mono_left (E.two.symm.subset.trans Set.inter_subset_right)

theorem separate : Disjoint (nodes E.leftPath) (nodes E.rightPath) :=
  E.left_only.mono_right (E.two.symm.subset.trans Set.inter_subset_right)

/-- All adjacencies of the induced graph on S are accounted for.
A seam edge is allowed to occur in both of its incident tiles. -/
theorem edges (hx : x ∈ S) (hy : y ∈ S) (e : G.Adj x y) :
    x ∈ E.A ∧ y ∈ E.A ∨ x ∈ E.B ∧ y ∈ E.B ∨ x ∈ E.C ∧ y ∈ E.C := by
  rcases E.first.split.edges _ hx _ hy e with h|h
  · exact .inl h
  exact .inr (E.second.split.edges _ h.1 _ h.2 e)

theorem intact (lt : l < t) (tr : t < r) (ti : t ≠ i) (tj : t ≠ j) :
    Disjoint (nodes E.leftPath ∪ nodes E.rightPath) (bar t) := by
  refine Set.disjoint_union_left.mpr ⟨E.first.intact _ lt tr ti,?_⟩
  rcases lt_or_gt_of_ne ti with h|h
  · exact E.right_only.mono_right (E.left.thread t lt h).sub
  exact E.second.intact t h tr tj

#print axioms joined
#print axioms cover
#print axioms left_sub
#print axioms middle_sub
#print axioms right_sub
#print axioms left_only
#print axioms apart
#print axioms one
#print axioms two
#print axioms right_only
#print axioms separate
#print axioms edges
#print axioms intact

end Division
end GNRS.Tiles
