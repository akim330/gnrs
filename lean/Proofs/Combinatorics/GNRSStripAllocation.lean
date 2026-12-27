import Proofs.Combinatorics.GNRSStripDivision

/-!
# Allocating both collars after the gate cut

The gate separation initially concerns only the parts outside
the two disks. Put each entire closed disk on its own side.
No edge of the original host can then run between the two sides,
because an edge leaving either disk must already occur in both
societies.
-/

noncomputable section
namespace GNRS.Strip
open SimpleGraph Disc Set

variable {V : Type*} {G H E : SimpleGraph V} {A B K J S T X Y Z D L R : Set V}
    {x y z : V} {P : List V}


/-- A partition of the live labels with the two full protected
cores assigned to opposite sides. -/
structure Allocation (E : SimpleGraph V) (Z K J A B : Set V) : Prop where
  cover : A ∪ B = Zᶜ
  apart : Disjoint A B
  first : K ⊆ A
  second : J ⊆ B
  cut : ∀ x ∈ A, ∀ y ∈ B, ¬ E.Adj x y

namespace Allocation
variable (a : Allocation E Z K J A B)
include a

lemma symm : Allocation E Z J K B A :=
  ⟨(Set.union_comm ..).trans a.cover,a.apart.symm,a.second,a.first,
    fun _ h _ m e => a.cut _ m _ h e.symm⟩

lemma alive : A ⊆ Zᶜ := Set.subset_union_left.trans a.cover.subset

lemma step (h : x ∈ A) (m : y ∉ Z) (e : E.Adj x y) : y ∈ A :=
  (a.cover.superset m).resolve_right fun b => a.cut x h y b e

lemma connected (p : (E.induce X).Connected) (sub : X ⊆ Zᶜ)
    (meets : (X ∩ A).Nonempty) : X ⊆ A := by
  obtain ⟨x,h,m⟩ := meets
  exact fun _ u => propagate (P := fun y => y ∈ A) p h m
    (fun _ _ _ t e b => a.step b (sub t) e) u

lemma path (h : x ∈ A) (p : Via E Zᶜ x y) : Via E A x y := by
  obtain ⟨U,sub,c,m,n⟩ := p
  exact ⟨U,a.connected c sub ⟨x,m,h⟩,c,m,n⟩

#print axioms symm
#print axioms alive
#print axioms step
#print axioms connected
#print axioms path
end Allocation
#print axioms Allocation
end GNRS.Strip

namespace GNRS.Flat.Halo
open SimpleGraph Disc Set Strip

variable {V : Type*} [Fintype V] {G P P' : SimpleGraph V}
    {Z K R J S D A B : Set V} {D₀ : Column.Rotation P} {D₁ : Column.Rotation P'}
    {L L' : List V} (l : Halo G Z K R D₀ L) (j : Halo G Z J S D₁ L')

/-- The old open side, with both closed disks reassigned. -/
def wing (A B : Set V) :=
  l.core ∪ (((A \ B) \ j.core) \ Z)

lemma placed (left : nodes L ⊆ A \ B)
    {x : V} (m : x ∈ l.wing j A B)
    (e : x ∈ l.society) : x ∈ A \ B := by
  rcases m with h|h
  · exact left ((l.society_iff.mp e).resolve_left (not_not.mpr h))
  exact h.1.1


lemma away (dis : Disjoint K J) : Disjoint (l.wing j A B) j.core := by
  apply Set.disjoint_left.mpr
  rintro x (a|a) b
  · exact Set.disjoint_left.mp dis a.1 b.1
  exact a.1.2 b

lemma raw (clear : Disjoint D l.core) (eq : A ∩ B = D) :
    l.wing j A B ⊆ (Z ∪ D)ᶜ := by
  rintro x (a|a) (m|m)
  · exact Set.disjoint_left.mp l.flat.clean a.1 m
  · exact Set.disjoint_right.mp clear a m
  · exact a.2 m
  exact a.1.1.2 (eq.superset m).2

theorem allocate (cut : Grid.Separation (l.rest ⊓ j.rest) A B)
    (left : nodes L ⊆ A \ B) (right : nodes L' ⊆ B \ A)
    (dis : Disjoint K J) (eq : A ∩ B = D) (clear : Disjoint D (l.core ∪ j.core ∪ Z)) :
    Allocation G (Z ∪ D) l.core j.core (l.wing j A B) (j.wing l B A) := by
  have lc := l.raw j (clear.mono_right (subset_union_left.trans subset_union_left)) eq
  have rc := j.raw l (clear.mono_right (subset_union_right.trans subset_union_left))
    ((Set.inter_comm B A).trans eq)
  refine ⟨Set.Subset.antisymm (union_subset lc rc) ?_,?_,subset_union_left,subset_union_left,?_⟩
  · intro x m
    by_cases a : x ∈ l.core
    · exact .inl (.inl a)
    by_cases b : x ∈ j.core
    · exact .inr (.inl b)
    have free : x ∉ Z := fun z => m (.inl z)
    rcases cut.cover.superset (Set.mem_univ x) with h|h
    · exact .inl (.inr ⟨⟨⟨h,fun n => m (.inr (eq.subset ⟨h,n⟩))⟩,b⟩,free⟩)
    exact .inr (.inr ⟨⟨⟨h,fun n => m (.inr (eq.subset ⟨n,h⟩))⟩,a⟩,free⟩)
  · apply Set.disjoint_left.mpr
    rintro x (a|a) (b|b)
    · exact Set.disjoint_left.mp dis a.1 b.1
    · exact b.1.2 a
    · exact a.1.2 b
    exact a.1.1.2 b.1.1.1
  intro x m y n adj
  have ax : x ∉ Z := fun u => lc m (.inl u)
  have ay : y ∉ Z := fun u => rc n (.inl u)
  have e := (l.outside_edge (Set.disjoint_left.mp (j.away l dis.symm) n) adj.symm ay ax).symm
  have f := j.outside_edge (Set.disjoint_left.mp (l.away j dis) m) adj ax ay
  exact cut.apart x (l.placed j left m (l.before e))
    y (j.placed l right n (j.before f.symm)) ⟨e,f⟩

#print axioms wing
#print axioms placed
#print axioms away
#print axioms raw
#print axioms allocate
end GNRS.Flat.Halo
