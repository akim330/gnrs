import Proofs.Combinatorics.GNRSGridCornerCut

/-!
# The orders of opposite corners

Intersect a separation `(A,B)` with the cut exposed by deleting an
edge inside `B \ A`. The first corner is already a separation, and it
retains the two large parts of `X`. Hence its order increases. The
opposite corner loses at least one unit of order, enough to put the
deleted edge back by inserting its first endpoint into the separator.
-/

namespace GNRS.Grid.Corner
open SimpleGraph

universe u
variable {V : Type u} {G : SimpleGraph V} {A B L R X : Set V} {x y : V}

/-- The first corner avoids the deleted edge since its first side
does not contain `x`. -/
lemma first (sep : Separation G A B) (c : Cut G X L R x y) (hx : x ∉ A) :
    Separation G (A ∩ L) (B ∪ R) := by
  constructor
  · ext z
    have h : z ∈ A ∪ B := sep.cover.symm ▸ Set.mem_univ _
    have h' : z ∈ L ∪ R := c.cover.symm ▸ Set.mem_univ _
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_univ] at *
    tauto
  · intro a ha b hb e
    have haB : a ∉ B := fun h ↦ ha.2 (Or.inl h)
    have haR : a ∉ R := fun h ↦ ha.2 (Or.inr h)
    by_cases h : b ∈ A
    · have hn : b ∉ L := fun h' ↦ hb.2 ⟨h, h'⟩
      have hu : b ∈ L ∪ R := c.cover.symm ▸ Set.mem_univ _
      have he := (c.only a ⟨ha.1.2, haR⟩ b ⟨hu.resolve_left hn, hn⟩ e).1
      exact hx (he ▸ ha.1.1)
    · have hu : b ∈ A ∪ B := sep.cover.symm ▸ Set.mem_univ _
      exact sep.apart a ⟨ha.1.1, haB⟩ b ⟨hu.resolve_left h, h⟩ e

/-- Inserting `x` into the opposite corner blocks the only possible
edge between the two open sides. -/
lemma second (sep : Separation G A B) (c : Cut G X L R x y) :
    Separation G (A ∪ L) (insert x (B ∩ R)) := by
  constructor
  · ext z
    have h : z ∈ A ∪ B := sep.cover.symm ▸ Set.mem_univ _
    have h' : z ∈ L ∪ R := c.cover.symm ▸ Set.mem_univ _
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_univ, Set.mem_insert_iff] at *
    tauto
  · intro a ha b hb e
    have hbA : b ∉ A := fun h ↦ hb.2 (Or.inl h)
    have hbL : b ∉ L := fun h ↦ hb.2 (Or.inr h)
    have hbB := (show b ∈ A ∪ B from sep.cover.symm ▸ Set.mem_univ _).resolve_left hbA
    have hbR := (show b ∈ L ∪ R from c.cover.symm ▸ Set.mem_univ _).resolve_left hbL
    by_cases h : a ∈ B
    · have hn : a ∉ R := fun h' ↦ ha.2 (Set.mem_insert_of_mem _ ⟨h, h'⟩)
      have hu : a ∈ L ∪ R := c.cover.symm ▸ Set.mem_univ _
      have he := (c.only a ⟨hu.resolve_right hn, hn⟩ b ⟨hbR, hbL⟩ e).1
      exact ha.2 (Set.mem_insert_iff.mpr (Or.inl he))
    · have hu : a ∈ A ∪ B := sep.cover.symm ▸ Set.mem_univ _
      exact sep.apart a ⟨hu.resolve_right h, h⟩ b ⟨hbB, hbA⟩ e

variable [Fintype V]

/-- Before the repair, the corner separators have the same union
and intersection as the original separators when each pair covers. The
two containments used below hold for arbitrary sets. -/
lemma orders (A B L R : Set V) :
    ((A ∩ L) ∩ (B ∪ R)).ncard + ((A ∪ L) ∩ (B ∩ R)).ncard ≤
      (A ∩ B).ncard + (L ∩ R).ncard := by
  rw [← Set.ncard_union_add_ncard_inter, ← Set.ncard_union_add_ncard_inter (A ∩ B)]
  apply Nat.add_le_add <;> refine Set.ncard_le_ncard ?_ <;> intro z hz <;>
    simp only [Set.mem_union, Set.mem_inter_iff] at hz ⊢ <;> tauto

/-- The first corner still separates the marked vertices into the
same two large parts, or larger ones, since all of `X` lies in `A`. -/
private lemma first_large (linked : WellLinked G X) (sep : Separation G A B)
    (left : X ⊆ A) (c : Cut G X L R x y) (hx : x ∉ A) :
    (L ∩ R).ncard < ((A ∩ L) ∩ (B ∪ R)).ncard := by
  by_contra! h
  have hn := c.enough
  rcases linked _ _ (first sep c hx) (by omega) with h' | h'
  · have sub : X ∩ L ⊆ X ∩ (A ∩ L) := fun _ hz ↦ ⟨hz.1, left hz.1, hz.2⟩
    exact (not_le.mpr c.largeLeft) ((Set.ncard_le_ncard sub).trans (h'.trans h))
  · have sub : X ∩ R ⊆ X ∩ (B ∪ R) := fun _ hz ↦ ⟨hz.1, Or.inr hz.2⟩
    exact (not_le.mpr c.largeRight) ((Set.ncard_le_ncard sub).trans (h'.trans h))

/-- The drop in the order of the opposite corner pays for the repair. -/
lemma second_small (linked : WellLinked G X) (sep : Separation G A B)
    (left : X ⊆ A) (c : Cut G X L R x y) (hx : x ∉ A) :
    ((A ∪ L) ∩ insert x (B ∩ R)).ncard ≤ (A ∩ B).ncard := by
  have sub : (A ∪ L) ∩ insert x (B ∩ R) ⊆ insert x ((A ∪ L) ∩ (B ∩ R)) := by
    rintro z ⟨hz, rfl | h⟩
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ ⟨hz, h⟩
  have h := (Set.ncard_le_ncard sub).trans (Set.ncard_insert_le _ _)
  have ho := orders A B L R
  have hl := first_large linked sep left c hx
  omega

/-- The repaired second side misses a neighbor of `x` on its open side
of the cut. Separation forces this neighbor to lie in `B`. -/
lemma second_strict (linked : WellLinked G X) (sep : Separation G A B)
    (left : X ⊆ A) (c : Cut G X L R x y) (hx : x ∈ B \ A) :
    insert x (B ∩ R) ⊂ B := by
  obtain ⟨z, hz, e⟩ := c.neighbor linked (fun h ↦ hx.2 (left h))
  have hzB : z ∈ B := by
    by_contra hn
    have hu : z ∈ A ∪ B := sep.cover.symm ▸ Set.mem_univ _
    exact sep.apart z ⟨hu.resolve_right hn, hn⟩ x hx e.symm
  refine (Set.ssubset_iff_of_subset (Set.insert_subset hx.1 Set.inter_subset_left)).mpr ?_
  exact ⟨z, hzB, fun h ↦ hz.2 (((Set.mem_insert_iff.mp h).resolve_left e.ne.symm).2)⟩

#print axioms first
#print axioms second
#print axioms orders
#print axioms first_large
#print axioms second_small
#print axioms second_strict

end GNRS.Grid.Corner
