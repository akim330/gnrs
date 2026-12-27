import Proofs.Combinatorics.GNRSSteinerState

/-!
# A local update of the free region

Both kinds of update assign a subset `A` of the current free component
`S`. The remaining free vertices there get the new bag `C`. For each
newly assigned point we retain the union of the original and new bags,
so no older guard certificate is discarded at that point.
-/

noncomputable section
open scoped Classical
namespace GNRS.Steiner
open SimpleGraph Problem Finset

variable {V : Type*} {G : SimpleGraph V} {l : V → V → ℝ}
  {s s' : Stage V} {S A : Set V} {B C : Finset ℕ}
  {x y : V} {d : ℝ} {h i j : ℕ}

/-- Basic guarantees of changing one region and no other. -/
structure Edit (s s' : Stage V) (S A : Set V) (B C : Finset ℕ) : Prop where
  sub : A ⊆ S
  base : S ⊆ s.free
  positive : ∀ x ∈ A, 0 < s'.rank x
  rank : ∀ x ∉ A, s'.rank x = s.rank x
  center : ∀ x ∉ A, s'.center x = s.center x
  fresh : ∀ x ∈ A, s'.bag x = B ∪ C
  rest : ∀ x ∈ S, x ∉ A → s'.bag x = C
  out : ∀ x ∉ S, s'.bag x = s.bag x

/-- Supply ranks and cluster names only for the points being assigned. -/
theorem Zone.edit (Z : Zone G s S B) (sub : A ⊆ S) (C : Finset ℕ) (a : V → ℕ)
    (c : V → V) (pos : ∀ x ∈ A, 0 < a x) :
    ∃ s' : Stage V, Edit s s' S A B C ∧ ∀ x ∈ A, s'.rank x = a x ∧ s'.center x = c x := by
  let s' : Stage V := ⟨fun x => if x ∈ A then a x else s.rank x,
    fun x => if x ∈ A then c x else s.center x,
    fun x => if x ∈ A then B ∪ C else if x ∈ S then C else s.bag x⟩
  refine ⟨s', ⟨sub, Z.sub, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact fun x hx => by simpa [s', hx] using pos x hx
  · exact fun _ h => ite_eq_right h
  · exact fun _ h => ite_eq_right h
  · exact fun _ h => ite_eq_left h
  · exact fun _ h e => by simp [s', h, e]
  · exact fun x h => by simp [s', h, mt (@sub x) h]
  · exact fun x h => by simp [s', h]

namespace Edit
variable (E : Edit s s' S A B C)

include E

theorem free (hx : x ∈ s'.free) : x ∈ s.free ∧ x ∉ A := by
  change s'.rank x = 0 at hx
  have h : x ∉ A := fun e => (E.positive _ e).ne' hx
  exact ⟨(E.rank x h).symm.trans hx, h⟩

theorem free_iff : x ∈ s'.free ↔ x ∈ s.free ∧ x ∉ A :=
  ⟨E.free, fun h => (E.rank x h.2).trans h.1⟩

theorem count [Finite V] : s'.count ≤ s.count :=
  Set.ncard_le_ncard (s := s'.free) (fun _ h => (E.free h).1)

theorem decreases [Finite V] (ha : A.Nonempty) : s'.count < s.count := by
  apply Set.ncard_lt_ncard (s := s'.free) (t := s.free)
  obtain ⟨x, hx⟩ := ha
  exact ⟨fun _ h => (E.free h).1, fun sub => (E.free (sub (E.base (E.sub hx)))).2 hx⟩

theorem outside (hx : 0 < s.rank x) : x ∉ S := fun h => hx.ne' (E.base h)

theorem unchanged (hx : 0 < s.rank x) :
    s'.rank x = s.rank x ∧ s'.center x = s.center x ∧ s'.bag x = s.bag x := by
  have h := E.outside hx
  exact ⟨E.rank _ (mt (@E.sub x) h), E.center _ (mt (@E.sub x) h), E.out _ h⟩

theorem mono (x : V) : s.rank x ≤ s'.rank x := by
  by_cases h : x ∈ A
  · exact le_trans (show s.rank x ≤ 0 from (show s.rank x = 0 from E.base (E.sub h)).le)
      (Nat.zero_le _)
  · exact (E.rank x h).symm.le

theorem below (i : ℕ) : s'.below i ⊆ s.below i := fun x h => (E.mono x).trans h

theorem touch (hi : 0 < i) (hj : 0 < j) (h : s.touch G i j) : s'.touch G i j := by
  obtain ⟨x, y, hx, hy, e⟩ := h
  exact ⟨x, y, (E.unchanged (hi.trans_eq hx.symm)).1.trans hx,
    (E.unchanged (hj.trans_eq hy.symm)).1.trans hy, e⟩

theorem part (hx : 0 < s.rank x) : s.part x ⊆ s'.part x := by
  rintro z ⟨e, e'⟩
  have hz := E.unchanged (hx.trans_eq e.symm)
  have hu := E.unchanged hx
  exact ⟨hz.1.trans (e.trans hu.1.symm), hz.2.1.trans (e'.trans hu.2.1.symm)⟩

/-- A new free region inherits its old adjacency information except
for dropped entries, none of which may touch the region. -/
theorem frame [Finite V] (Z : Zone G s S B) (F : Frame G h s)
    (width : (B ∪ C).card ≤ h)
    (valid : ∀ i ∈ C, s'.count < i)
    (new : ∀ x ∈ A, s'.rank x ∈ C)
    (keep : ∀ x ∈ S, ∀ y, 0 < s.rank y → G.Adj x y → s.rank y ∈ C)
    (clique : ∀ i ∈ C, ∀ j ∈ C, i ≠ j → s'.touch G i j)
    (linked : ∀ i, 0 < i → Area G {x | s'.rank x = i}) :
    Frame G h s' := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, linked⟩
  · intro x hx
    by_cases e : x ∈ A
    · exact valid _ (new x e)
    · rw [E.rank x e] at hx ⊢
      exact E.count.trans_lt (F.age x hx)
  · intro x
    by_cases hx : x ∈ S
    · by_cases e : x ∈ A
      · rwa [E.fresh _ e]
      · rw [E.rest _ hx e]
        exact (card_le_card subset_union_right).trans width
    · rw [E.out _ hx]
      exact F.width x
  · intro x i hi
    by_cases hx : x ∈ S
    · by_cases e : x ∈ A
      · rw [E.fresh _ e, mem_union] at hi
        exact hi.elim (fun t => E.count.trans_lt (Z.age F t)) (valid i)
      · rw [E.rest _ hx e] at hi
        exact valid i hi
    · rw [E.out _ hx] at hi
      exact E.count.trans_lt (F.valid x i hi)
  · intro x hx y hy e
    obtain ⟨xo, xa⟩ := E.free hx
    obtain ⟨yo, ya⟩ := E.free hy
    by_cases xs : x ∈ S
    · rw [E.rest x xs xa, E.rest y (Z.closed _ xs _ yo e) ya]
    · rw [E.out x xs, E.out y (fun h => xs (Z.closed _ h _ xo e.symm))]
      exact F.same _ xo _ yo e
  · intro x hx y hy e
    obtain ⟨xo, xa⟩ := E.free hx
    by_cases ya : y ∈ A
    · rw [E.rest _ (Z.closed _ (E.sub ya) _ xo e.symm) xa]
      exact new y ya
    rw [E.rank y ya] at hy ⊢
    by_cases xs : x ∈ S
    · rw [E.rest x xs xa]
      exact keep x xs y hy e
    · rw [E.out x xs]
      exact F.visible _ xo _ hy e
  · intro x hx i hi j hj ne
    obtain ⟨xo, xa⟩ := E.free hx
    by_cases xs : x ∈ S
    · rw [E.rest x xs xa] at hi hj
      exact clique i hi j hj ne
    rw [E.out x xs] at hi hj
    exact E.touch (lt_of_le_of_lt (Nat.zero_le _) (F.valid x i hi))
      (lt_of_le_of_lt (Nat.zero_le _) (F.valid x j hj)) (F.clique x xo i hi j hj ne)

end Edit

#print axioms Zone.edit
#print axioms Edit.free
#print axioms Edit.free_iff
#print axioms Edit.count
#print axioms Edit.decreases
#print axioms Edit.outside
#print axioms Edit.unchanged
#print axioms Edit.mono
#print axioms Edit.below
#print axioms Edit.touch
#print axioms Edit.part
#print axioms Edit.frame

end GNRS.Steiner
