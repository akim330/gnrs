import Proofs.Combinatorics.GNRSDepthEdges

/-!
# Trimming each bag to its two adhesions and prescribed rim site

The union of all adhesion sets and the rim is the retained part
of the vortex. A retained point in a raw bag is either that
site's rim point or belongs to one of the two adjacent adhesions.
Every omitted vertex occurs in just one raw bag.
-/

noncomputable section
open scoped Classical
namespace GNRS.Depth
open SimpleGraph Grid

universe u
variable {V : Type u} {G : SimpleGraph V} {A B C D S T X Y : Set V}
  {n k t r : ℕ} {rim : Fin n → V}


namespace Sequence
variable (U : Sequence G rim k) {i j b : Fin n} {x y : V}


/-- Vertices retained in the ordered part of the vortex. -/
def core : Set V := Set.range rim ∪ {x | ∃ t, x ∈ U.boundary t}

/-- Restrict all bags to the single retained vertex set. -/
def bag (i : Fin n) := U.core ∩ U.raw i

theorem kept (i : Fin n) : rim i ∈ U.bag i := ⟨.inl ⟨i,rfl⟩,U.site i⟩

theorem inside (hx : x ∈ U.core) : x ∈ U.bag (U.slot x) := ⟨hx,U.at_slot x⟩

theorem carried (hx : x ∈ U.core) (hy : y ∈ U.core) (e : G.Adj x y) :
    ∃ i, x ∈ U.bag i ∧ y ∈ U.bag i := by
  obtain ⟨i,xi,yi⟩ := U.edge e
  exact ⟨i,⟨hx,xi⟩,hy,yi⟩

theorem trimmed (i : Fin n) :
    U.bag i = insert (rim i) (U.boundary i.val ∪ U.boundary (i.val+1)) := by
  ext x
  constructor
  · rintro ⟨(⟨j,rfl⟩ | ⟨t,ht⟩),hi⟩
    · rcases lt_trichotomy j i with lt | eq | gt
      · exact .inr (.inl ⟨U.left_rim lt,hi.2⟩)
      · exact .inl (congrArg rim eq)
      · exact .inr (.inr ⟨hi.1,U.right_rim gt⟩)
    · rcases le_or_gt t i.val with le | gt
      · exact .inr (.inl ⟨U.grow le ht.1,hi.2⟩)
      · exact .inr (.inr ⟨hi.1,U.shrink gt ht.2⟩)
  · rintro (rfl | hx | hx)
    · exact U.kept i
    · exact ⟨.inr ⟨_,hx⟩,U.grow (Nat.le_succ i.val) hx.1,hx.2⟩
    · exact ⟨.inr ⟨_,hx⟩,hx.1,U.shrink (Nat.le_succ i.val) hx.2⟩

theorem width (i : Fin n) : (U.bag i).ncard ≤ 2 * (k-1) + 1 := by
  rw [U.trimmed]
  apply (Set.ncard_insert_le _ _).trans
  apply Nat.add_le_add_right _ 1
  apply (Set.ncard_union_le _ _).trans
  have a : (U.boundary i.val).ncard < k := U.small _
  have b : (U.boundary (i.val+1)).ncard < k := U.small _
  omega

theorem contiguous (ib : i ≤ b) (bj : b ≤ j) (hi : x ∈ U.bag i) (hj : x ∈ U.bag j) :
    x ∈ U.bag b := ⟨hi.1,U.interval ib bj hi.2 hj.2⟩

theorem unique (hx : x ∉ U.core) (hi : x ∈ U.raw i) : U.slot x = i := by
  rcases lt_trichotomy (U.slot x) i with lt | eq | gt
  · exact (hx (.inr ⟨_,U.split lt (U.at_slot x) hi⟩)).elim
  · exact eq
  · exact (hx (.inr ⟨_,U.split gt hi (U.at_slot x)⟩)).elim

/-- On an edge outside the retained set, the omitted region
is the same for both vertices. -/
theorem same (hx : x ∉ U.core) (hy : y ∉ U.core) (e : G.Adj x y) :
    U.slot x = U.slot y := by
  obtain ⟨i,xi,yi⟩ := U.edge e
  exact (U.unique hx xi).trans (U.unique hy yi).symm

/-- Every neighbor on the retained side is in the assigned bag. -/
theorem attach (hx : x ∉ U.core) (hy : y ∈ U.core) (e : G.Adj x y) :
    y ∈ U.bag (U.slot x) := by
  obtain ⟨i,xi,yi⟩ := U.edge e
  rw [U.unique hx xi]
  exact ⟨hy,yi⟩

#print axioms core
#print axioms bag
#print axioms kept
#print axioms inside
#print axioms carried
#print axioms trimmed
#print axioms width
#print axioms contiguous
#print axioms unique
#print axioms same
#print axioms attach

end Sequence
end GNRS.Depth
