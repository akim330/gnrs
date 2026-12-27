import Proofs.Combinatorics.GNRSGridTarget

/-!
# The cut witnessed by an essential edge

Deleting an edge in a minimal well-linked graph gives two large sides
separated by too few vertices. The deleted edge must be the unique edge
between their open sides in the original graph. Each unmarked endpoint
has another neighbor on its own open side, or it could be moved across
the cut without changing any relevant count.
-/

namespace GNRS.Grid.Corner
open SimpleGraph

universe u
variable {V : Type u} {G : SimpleGraph V} {L R X : Set V} {x y : V}

/-- A cut violating well-linkedness except for the edge from `x` to `y`. -/
structure Cut (G : SimpleGraph V) (X L R : Set V) (x y : V) : Prop where
  cover : L ∪ R = Set.univ
  left : x ∈ L \ R
  right : y ∈ R \ L
  only : ∀ a ∈ L \ R, ∀ b ∈ R \ L, G.Adj a b → a = x ∧ b = y
  enough : 2 * (L ∩ R).ncard + 2 ≤ X.ncard
  largeLeft : (L ∩ R).ncard < (X ∩ L).ncard
  largeRight : (L ∩ R).ncard < (X ∩ R).ncard

/-- The two endpoints can be interchanged with the sides. -/
lemma Cut.flip (c : Cut G X L R x y) : Cut G X R L y x where
  cover := (Set.union_comm R L).trans c.cover
  left := c.right
  right := c.left
  only a ha b hb e := (c.only b hb a ha e.symm).symm
  enough := by rw [Set.inter_comm]; exact c.enough
  largeLeft := by rw [Set.inter_comm R L]; exact c.largeRight
  largeRight := by rw [Set.inter_comm R L]; exact c.largeLeft

/-- The failure after deletion actually puts the two endpoints on
opposite open sides. Orient the witness with `x` on the left. -/
lemma cut_of_delete (linked : WellLinked G X)
    (lost : ¬ WellLinked (G.deleteEdges {s(x,y)}) X) :
    ∃ L R, Cut G X L R x y := by
  unfold WellLinked at lost
  push Not at lost
  obtain ⟨L, R, sep, hn, hl, hr⟩ := lost
  have crossing : ∃ a ∈ L \ R, ∃ b ∈ R \ L, G.Adj a b := by
    by_contra! h
    rcases linked L R ⟨sep.cover, h⟩ hn with h | h
    · exact (not_le.mpr hl) h
    · exact (not_le.mpr hr) h
  have edge : ∀ a ∈ L \ R, ∀ b ∈ R \ L, G.Adj a b → s(a,b) = s(x,y) := by
    intro a ha b hb e
    by_contra ne
    exact sep.apart a ha b hb (deleteEdges_adj.mpr ⟨e, ne⟩)
  obtain ⟨a, ha, b, hb, e⟩ := crossing
  have eq := edge a ha b hb e
  have c : Cut G X L R a b := by
    refine ⟨sep.cover, ha, hb, ?_, hn, hl, hr⟩
    intro u hu v hv f
    rcases Sym2.eq_iff.mp ((edge u hu v hv f).trans eq.symm) with h | h
    · exact h
    · exact (hu.2 (h.1.symm ▸ hb.1)).elim
  rcases Sym2.eq_iff.mp eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨L, R, c⟩
  · exact ⟨R, L, c.flip⟩

/-- Transferring a vertex from one open side to the other preserves
the separator itself. -/
lemma move_inter (hx : x ∈ L \ R) : (L \ {x}) ∩ insert x R = L ∩ R := by
  ext z
  by_cases h : z = x
  · simp [h, hx.2]
  · simp [h]

/-- A transfer gives a genuine separation if the vertices left behind
have no edges to the new opposite side. -/
lemma move (cov : L ∪ R = Set.univ)
    (no : ∀ a ∈ L \ R, a ≠ x → ∀ b ∈ insert x (R \ L), ¬ G.Adj a b) :
    Separation G (L \ {x}) (insert x R) := by
  constructor
  · ext z
    have hz : z ∈ L ∪ R := cov.symm ▸ Set.mem_univ _
    by_cases h : z = x
    · simp [h]
    · simpa [h] using hz
  · intro a ha b hb
    have ha' : a ∈ L \ R := ⟨ha.1.1, fun h ↦ ha.2 (Set.mem_insert_of_mem _ h)⟩
    apply no a ha' (Set.notMem_singleton_iff.mp ha.1.2) b
    by_cases h : b = x
    · exact Or.inl h
    · exact Or.inr ⟨(Set.mem_insert_iff.mp hb.1).resolve_left h,
        fun hbL ↦ hb.2 ⟨hbL, Set.notMem_singleton_iff.mpr h⟩⟩

/-- If `x` had no neighbor in its own open side, moving it would
contradict well-linkedness in the graph before deletion. -/
lemma Cut.neighbor [Fintype V] (c : Cut G X L R x y) (linked : WellLinked G X)
    (hx : x ∉ X) : ∃ z ∈ L \ R, G.Adj x z := by
  by_contra! no
  have sep : Separation G (L \ {x}) (insert x R) := by
    apply move c.cover
    rintro a ha ne b (rfl | hb) e
    · exact no a ha e.symm
    · exact ne (c.only a ha b hb e).1
  have h := linked _ _ sep (by rw [move_inter c.left]; exact c.enough)
  rw [move_inter c.left] at h
  rcases h with h | h
  · have sub : X ∩ L ⊆ X ∩ (L \ {x}) := fun z hz ↦
      ⟨hz.1, hz.2, Set.notMem_singleton_iff.mpr (fun he ↦ hx (he ▸ hz.1))⟩
    exact (not_le.mpr c.largeLeft) ((Set.ncard_le_ncard sub).trans h)
  · have sub : X ∩ R ⊆ X ∩ insert x R := fun z hz ↦
      ⟨hz.1, Set.mem_insert_of_mem _ hz.2⟩
    exact (not_le.mpr c.largeRight) ((Set.ncard_le_ncard sub).trans h)

#print axioms Cut
#print axioms Cut.flip
#print axioms cut_of_delete
#print axioms move_inter
#print axioms move
#print axioms Cut.neighbor

end GNRS.Grid.Corner
