import Proofs.Combinatorics.GNRSSteinerBuffer

/-!
# Guarding a lost group

A walk to any possible future point of the lost group must exit the
current free region. If it avoids older groups, its first outside point
is a seed used in the buffer growth. Every free vertex left afterwards
is therefore too far away for such a short walk. This argument guards
against subsequent enlargement of the lost group as well.
-/

noncomputable section
open scoped Classical
namespace GNRS.Steiner
open SimpleGraph Problem Finset

variable {V : Type*} {G : SimpleGraph V} {l : V → V → ℝ}
  {s s' : Stage V} {S A : Set V} {B : Finset ℕ} {d : ℝ} {h i j : ℕ}
  {x y : V} {c : V → V}

namespace Grow
variable (N : Grow G l d s s' S A B i c)
include N

/-- Every accepted endpoint for an old group was already possible. -/
theorem accepts (Z : Zone G s S B) (F : Frame G h s) (a : s'.accepts j y) :
    s.accepts j y := by
  rcases a with r | ⟨yf, b⟩
  · by_cases h : y ∈ A
    · obtain ⟨pos, _, z, hz, e⟩ := N.fill.lands _ h
      refine .inr ⟨Z.sub (N.sub h), ?_⟩
      rw [Z.bag _ (N.sub h), ← r, N.inherit_rank _ h]
      exact Z.edge F hz pos e
    · exact .inl ((N.rank _ h).symm.trans r)
  · obtain ⟨yo, ya⟩ := N.free yf
    refine .inr ⟨yo, ?_⟩
    by_cases ys : y ∈ S
    · rw [N.rest _ ys ya] at b
      rw [Z.bag _ ys]
      exact mem_of_mem_erase b
    · rwa [N.out _ ys] at b

/-- No point in this region can still belong to the dropped group. -/
theorem beyond (hi : 0 < i) (a : s'.accepts i y) : y ∉ S := by
  intro ys
  rcases a with r | ⟨yf, b⟩
  · by_cases h : y ∈ A
    · rw [N.inherit_rank _ h] at r
      exact (N.fill.lands _ h).2.1.ne r
    · rw [N.rank _ h, show s.rank y = 0 from N.base ys] at r
      exact hi.ne r
  · rw [N.rest _ ys (N.free yf).2] at b
    exact (mem_erase.mp b).1 rfl

/-- The first exit on a short walk to the old group is a boundary
seed. The start would have been swallowed by the buffer. -/
theorem protected_walk (hl : Lengths G l) (Z : Zone G s S B) (hi : 0 < i)
    (hx : x ∈ S) (ha : x ∉ A) (p : G.Walk x y) (hp : Inside (s'.below i) p)
    (lp : Signed.cost l p ≤ d) (ay : s'.accepts i y) : False := by
  rcases first_exit S p hx with inside | ⟨v, w, q, e, r, rfl, hq, out⟩
  · exact N.beyond hi ay inside.right
  have free : w ∉ s.free := fun h => out (Z.closed v hq.right w h e)
  have pos : 0 < s.rank w := Nat.pos_of_ne_zero free
  have le : s.rank w ≤ i := N.toEdit.below i (hp.suffix _
    (r.support_subset_support_cons e r.start_mem_support))
  have ne : s.rank w ≠ i := fun h => N.missing ⟨v, hq.right, w, e, h⟩
  have seed : w ∈ rim G s S i := ⟨pos, lt_of_le_of_ne le ne, v, hq.right, e⟩
  have h1 : Inside (S ∪ rim G s S i) q := hq.mono Set.subset_union_left
  have h2 : Inside (S ∪ rim G s S i) (.cons e .nil) :=
    (inside_nil G (.inr seed : w ∈ S ∪ rim G s S i)).cons e h1.right
  apply ha
  apply N.fill.cover x hx w seed _ (h1.append h2)
  rw [Signed.cost_append, Signed.cost_cons] at lp
  rw [Signed.cost_append, Signed.cost_cons, Signed.cost_nil]
  linarith only [hl.cost_nonneg r, lp]

theorem buffered [Finite V] (hl : Lengths G l) (hd : 0 < d)
    (Z : Zone G s S B) (H : Buffered G l h d s) : Buffered G l h d s' := by
  refine N.toEdit.preserve hd Z H (N.frame Z H.toFrame) ?_ ?_ ?_
    (fun _ hx => N.reserve Z H hx) ?_
  · intro z hz k hk
    exact mem_filter.mpr ⟨mem_of_mem_erase (mem_filter.mp hk).1, (mem_filter.mp hk).2⟩
  · exact fun _ _ _ _ _ _ a => .inl (N.accepts Z H.toFrame a)
  · intro j hj lost x hx ha y p hp lp ay
    have eq : j = i := by_contra fun n => lost (mem_erase.mpr ⟨n, hj⟩)
    subst j
    exact N.protected_walk hl Z (lt_of_le_of_lt (Nat.zero_le _) (Z.age H.toFrame hj))
      hx ha p hp lp ay
  · intro x hx
    apply N.toEdit.inherit_pack H hx
    intro y hy
    obtain ⟨a, ha, ca, _⟩ := N.old (hx.trans_eq hy.symm)
    exact ⟨a, ha.trans hy, ca⟩

end Grow

/-- Grow along the boundary, even if the relevant boundary is empty.
The free count never increases, and the local bag strictly shrinks
when there is no actual assignment. -/
theorem Zone.grow [Fintype V] (Z : Zone G s S B) (H : Buffered G l h d s)
    (hl : Lengths G l) (hd : 0 < d) (hi : i ∈ B) (miss : ¬ Sees G s S i) :
    ∃ s' : Stage V, Buffered G l h d s' ∧
      (s'.count < s.count ∨ s'.count ≤ s.count ∧ Zone G s' S (B.erase i)) := by
  have area : Area G (S ∪ rim G s S i) := by
    apply Z.area.with_boundary Z.ne
    rintro z ⟨_, _, y, hy, e⟩
    exact .inr ⟨y, hy, e.symm⟩
  obtain ⟨A, c, fill⟩ := Steiner.fill hl hd area
  obtain ⟨s', E, names⟩ := Z.edit fill.sub (B.erase i) (s.rank ∘ c) (s.center ∘ c)
    (fun x hx => (fill.lands _ hx).1)
  have N : Grow G l d s s' S A B i c :=
    ⟨E, hi, miss, fill, fun _ h => (names _ h).1, fun _ h => (names _ h).2⟩
  refine ⟨s', N.buffered hl hd Z H, ?_⟩
  by_cases ha : A.Nonempty
  · exact .inl (E.decreases ha)
  · exact .inr ⟨E.count, Z.ne, fun x hx => E.free_iff.mpr ⟨Z.sub hx, fun h => ha ⟨x, h⟩⟩,
      Z.area, fun _ hx _ hy => Z.closed _ hx _ (E.free hy).1,
      fun x hx => E.rest x hx (fun h => ha ⟨x, h⟩)⟩

#print axioms Grow.accepts
#print axioms Grow.beyond
#print axioms Grow.protected_walk
#print axioms Grow.buffered
#print axioms Zone.grow

end GNRS.Steiner
