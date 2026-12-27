import Proofs.Combinatorics.GNRSGridCornerOrder

/-!
# Two well-linked sets in an edge-minimal graph

No low-order separation can put all of `X` on one side and a large
part of `Y` on the other. Choose an inclusion-minimal second side.
It contains many vertices of `Y`, so an isolated vertex of the open
side could be moved away. An edge in the open side now supplies a cut.
One of the two repaired opposite corners retains enough vertices of
`Y` to contradict minimality.
-/

namespace GNRS.Grid
open SimpleGraph

universe u
variable {V : Type u} {G : SimpleGraph V} {A B X Y : Set V} {m : ℕ}

namespace Corner

/-- A candidate second side for the forbidden separation. -/
private def Remote (G : SimpleGraph V) (X Y : Set V) (m : ℕ) (B : Set V) : Prop :=
  ∃ A, Separation G A B ∧ (A ∩ B).ncard < m ∧ X ⊆ A ∧ m ≤ (Y ∩ B).ncard

variable [Fintype V]

/-- Count a set by covering it with two possibly overlapping parts. -/
private lemma count (S : Set V) (cov : A ∪ B = Set.univ) :
    S.ncard ≤ (S ∩ A).ncard + (S ∩ B).ncard := by
  have sub : S ⊆ (S ∩ A) ∪ (S ∩ B) := by rw [← Set.inter_union_distrib_left, cov]; simp
  exact (Set.ncard_le_ncard sub).trans (Set.ncard_union_le _ _)

/-- Minimality forces an edge in the open side. If `x` is isolated
there, transferring it preserves the order and loses at most one point
of `Y`, so the smaller side still qualifies. -/
private lemma inner_edge (positive : 0 < m) (sep : Separation G A B)
    (small : (A ∩ B).ncard < m) (left : X ⊆ A) (many : 2 * m ≤ (Y ∩ B).ncard)
    (least : ∀ C ⊂ B, ¬ Remote G X Y m C) :
    ∃ x ∈ B \ A, ∃ y ∈ B \ A, G.Adj x y := by
  have hn : ¬ B ⊆ A := by
    intro h
    have sub : Y ∩ B ⊆ A ∩ B := fun _ hz ↦ ⟨h hz.2, hz.2⟩
    have := Set.ncard_le_ncard sub
    omega
  obtain ⟨x, hxB, hxA⟩ := Set.not_subset.mp hn
  by_contra! no
  have hx : x ∈ B \ A := ⟨hxB, hxA⟩
  have shifted : Separation G (B \ {x}) (insert x A) := by
    apply move ((Set.union_comm B A).trans sep.cover)
    rintro a ha _ b (rfl | hb) e
    · exact no a ha b hx e
    · exact sep.apart b hb a ha e.symm
  have sub : B \ {x} ⊂ B :=
    (Set.ssubset_iff_of_subset Set.sdiff_subset).mpr
      ⟨x, hxB, fun h ↦ h.2 (Set.mem_singleton x)⟩
  apply least _ sub
  refine ⟨insert x A, ?_, ?_, left.trans (Set.subset_insert _ _), ?_⟩
  · exact ⟨(Set.union_comm _ _).trans shifted.cover,
      fun a ha b hb e ↦ shifted.apart b hb a ha e.symm⟩
  · rw [Set.inter_comm, move_inter hx, Set.inter_comm B A]
    exact small
  · have inc : Y ∩ B ⊆ insert x (Y ∩ (B \ {x})) := by
      intro z hz
      by_cases h : z = x
      · exact Or.inl h
      · exact Or.inr ⟨hz.1, hz.2, Set.notMem_singleton_iff.mpr h⟩
    have := (Set.ncard_le_ncard inc).trans (Set.ncard_insert_le _ _)
    omega

/-- Neither repaired corner can retain `m` points of the second set. -/
private lemma few {L R : Set V} {x y : V} (linked : WellLinked G X)
    (sep : Separation G A B) (small : (A ∩ B).ncard < m) (left : X ⊆ A)
    (least : ∀ C ⊂ B, ¬ Remote G X Y m C)
    (c : Cut G X L R x y) (hx : x ∈ B \ A) :
    ((Y ∩ B) ∩ R).ncard < m := by
  by_contra! h
  apply least _ (second_strict linked sep left c hx)
  refine ⟨A ∪ L, second sep c, (second_small linked sep left c hx.2).trans_lt small,
    left.trans Set.subset_union_left, h.trans (Set.ncard_le_ncard ?_)⟩
  exact fun _ hz ↦ ⟨hz.1.1, Set.mem_insert_of_mem x ⟨hz.1.2, hz.2⟩⟩

end Corner

open Corner in
/-- An edge-minimal graph preserving well-linkedness of `X` has no
low-order separation with all of `X` on one side and a large part
of a second well-linked set `Y` on the other. -/
theorem no_remote [Fintype V] (positive : 0 < m) (linked : WellLinked G X)
    (minimal : ∀ x y, G.Adj x y → ¬ WellLinked (G.deleteEdges {s(x,y)}) X)
    (other : WellLinked G Y) (many : 3 * m ≤ Y.ncard)
    (sep : Separation G A B) (small : (A ∩ B).ncard < m) (left : X ⊆ A)
    (right : m ≤ (Y ∩ B).ncard) : False := by
  let family := {C | Remote G X Y m C}
  have hne : family.Nonempty := ⟨B, A, sep, small, left, right⟩
  obtain ⟨D, ⟨C, cut, low, hX, hY⟩, hmin⟩ := family.toFinite.exists_minimal hne
  have least : ∀ E ⊂ D, ¬ Remote G X Y m E := fun E he h ↦ he.2 (hmin h he.1)
  -- Well-linkedness forces almost all of Y onto the minimal side.
  have large : 2 * m ≤ (Y ∩ D).ncard := by
    have h := count Y cut.cover
    rcases other _ _ cut (by omega) with h' | h' <;> omega
  obtain ⟨x, hx, y, hy, e⟩ := inner_edge positive cut low hX large least
  -- Both orientations of the cut exposed by this edge give smaller sides.
  obtain ⟨L, R, c⟩ := cut_of_delete linked (minimal x y e)
  have hR := few linked cut low hX least c hx
  have hL := few linked cut low hX least c.flip hy
  have h := count (Y ∩ D) c.cover
  omega

#print axioms Corner.Remote
#print axioms Corner.count
#print axioms Corner.inner_edge
#print axioms Corner.few
#print axioms no_remote

end GNRS.Grid
