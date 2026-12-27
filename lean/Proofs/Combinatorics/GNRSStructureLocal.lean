import Proofs.Combinatorics.GNRSStructureAdmissible

/-!
# Putting the prescribed clique into a central piece

The structural construction can ignore the incoming clique while
building its surface piece. It suffices that every discarded component
has bounded neighborhood and contains few prescribed vertices. Move
all prescribed vertices into the exceptional set of the center and
recompute the flaps. Each new flap lies in a unique old one, so the
old neighborhood together with the local prescribed vertices pays for
every new adhesion. There is no loss depending on recursion depth.
-/

noncomputable section
namespace GNRS.Structure
open SimpleGraph

variable {V : Type*} {G H : SimpleGraph V} {W X B C D : Set V}
  {q a g p w k : ℕ}

/-- The relatively small part of a region on the other side of a
separator. The bound is local in each discarded component. -/
structure LocalPiece (G : SimpleGraph V) (W X : Set V) (q a g p w : ℕ)
    (B : Set V) (H : SimpleGraph V) : Prop where
  sub : B ⊆ W
  covers : ∀ x ∈ B, ∀ y ∈ B, G.Adj x y → H.Adj x y
  good : Admissible a g p w B H
  joins : ∀ C, Flap G W B C → H.IsClique (rim G B C) ∧
    (rim G B C).ncard ≤ q ∧ (X ∩ C).ncard ≤ q

/-- Enlarging the central bag subdivides the old flaps. Every new
contact is either an old contact or a new site inside the old flap. -/
lemma Flap.enlarged (s : X ⊆ W) (h : Flap G W (B ∪ X) C) :
    ∃ D, Flap G W B D ∧ C ⊆ D ∧ rim G (B ∪ X) C ⊆ rim G B D ∪ (X ∩ D) := by
  have outside {x : V} (hx : x ∈ C) : x ∈ W \ B :=
    ⟨(h.sub hx).1, fun b => (h.sub hx).2 (Or.inl b)⟩
  obtain ⟨x,hx⟩ := h.nonempty
  obtain ⟨D,d,dx⟩ := Flap.exists_mem G (outside hx)
  have sub : C ⊆ D := fun _ hu => propagate h.conn (· ∈ D)
    (fun u _ p v hv => d.closed u p v (outside hv)) hx hu dx
  refine ⟨D,d,sub,?_⟩
  rintro y ⟨m,z,hz,e⟩
  by_cases b : y ∈ B
  · exact Or.inl ⟨b,z,sub hz,e⟩
  have n := m.resolve_left b
  exact Or.inr ⟨n,d.closed z (sub hz) y ⟨s n,b⟩ e.symm⟩

variable [Finite V]

/-- Realize a bounded request as a clique, without changing any
surviving original adjacency in the residual core. -/
theorem LocalPiece.center (b : LocalPiece G W X q a g p w B H)
    (large : Large G W X k) (spare : 2*q < k) :
    Center G W X k (Admissible (a + 2*k) g p w) (B ∪ X) (fill H X) := by
  have ne : X.Nonempty := Set.nonempty_of_ncard_ne_zero (by have := large.full; omega)
  refine ⟨Set.union_subset b.sub large.sub, ne.mono Set.subset_union_right,
    Set.subset_union_right, ?_, ?_, b.good.add (by rw [large.full]; omega), ?_⟩
  · intro _ hx _ _ diff
    exact ⟨diff,Or.inr (Or.inl hx)⟩
  · intro x hx y hy e
    refine ⟨e.ne,?_⟩
    rcases hx with m | m
    · rcases hy with n | n
      · exact Or.inl (b.covers x m y n e)
      exact Or.inr (Or.inr n)
    exact Or.inr (Or.inl m)
  intro C c
  obtain ⟨D,d,sub,part⟩ := c.enlarged large.sub
  obtain ⟨clique,size,few⟩ := b.joins D d
  have budget := (Set.ncard_union_le (rim G B D) (X ∩ D)).trans (Nat.add_le_add size few)
  have count := (Set.ncard_le_ncard part).trans budget
  have strict : (rim G (B ∪ X) C).ncard < k := by omega
  refine ⟨fill_clique clique (part.trans (Set.union_subset_union_right _ Set.inter_subset_left)),
    strict.le, ⟨Set.union_subset (fun _ hx => (c.sub hx).1)
      (rim_sub.trans (Set.union_subset b.sub large.sub)),?_⟩⟩
  intro all
  have lost : X ⊆ rim G (B ∪ X) C := fun _ hx =>
    (all (large.sub hx)).resolve_left (fun hc => (c.sub hc).2 (Or.inr hx))
  exact strict.not_ge (large.full.ge.trans (Set.ncard_le_ncard lost))

#print axioms LocalPiece
#print axioms Flap.enlarged
#print axioms LocalPiece.center

end GNRS.Structure
