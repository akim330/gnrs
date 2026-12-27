import Proofs.Combinatorics.GNRSPolygonExpand

/-!
# Repairing bags after dropping a bounded set of indices

In the combinatorial version of `sub:cut` in
`Papers/gnrs-article.tex`, positions without a site may carry a
bag. Thus one can use all the boundary matching pairs as positions.
Drop each deleted index and put its entire old bag into every new
bag. This costs at most m times the old maximum size for m dropped
indices. A vertex unaffected by the change has no old occurrence
at a deleted index. Its old connected occurrence graph therefore
still maps onto its new occurrence graph.
-/

noncomputable section
open scoped Classical
namespace GNRS.Vortex.Repair
open SimpleGraph Polygon Finset

variable {V U : Type*} {n w : ℕ} (bag : U → Set V)
  (del : Finset U) (slot : U → Fin (n+1)) (Z : Set V)

/-- Each old bag is used in its assigned position, and a dropped
bag is used at all positions. Deleted vertices are omitted. -/
def newBag (i : Fin (n+1)) : Set ↥(Zᶜ) :=
  {x | ∃ t, x.val ∈ bag t ∧ (t ∈ del ∨ slot t = i)}

lemma site (t : U) {x : ↥(Zᶜ)} (hx : x.val ∈ bag t) :
    x ∈ newBag bag del slot Z (slot t) := ⟨t, hx, .inr rfl⟩

/-- The old indices contributing to a new bag number at most the
number of deletions plus one, even if some indices are unused. -/
lemma contributors (inj : ∀ t ∉ del, ∀ u ∉ del, slot t = slot u → t = u)
    (i : Fin (n+1)) : ∃ S : Finset U, S.card ≤ del.card + 1 ∧
      ∀ t, t ∈ del ∨ slot t = i → t ∈ S := by
  by_cases he : ∃ t, t ∉ del ∧ slot t = i
  · obtain ⟨t, ht, rfl⟩ := he
    refine ⟨insert t del, (card_insert_of_notMem ht).le, ?_⟩
    intro u h
    by_cases hu : u ∈ del
    · exact mem_insert_of_mem hu
    exact mem_insert.mpr (.inl (inj u hu t ht (h.resolve_left hu)))
  · refine ⟨del, Nat.le_succ _, ?_⟩
    intro t h
    by_contra ht
    exact he ⟨t, ht, h.resolve_left ht⟩

/-- A finite union of bags is bounded by the sum of their sizes. -/
lemma union_bound (small : ∀ t, (bag t).ncard ≤ w) (S : Finset U) :
    {x | ∃ t ∈ S, x ∈ bag t}.ncard ≤ S.card * w := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert t S ht ih =>
    have eq : {x | ∃ u ∈ insert t S, x ∈ bag u} = bag t ∪ {x | ∃ u ∈ S, x ∈ bag u} := by
      ext x
      simp [or_and_right, exists_or]
    rw [eq, card_insert_of_notMem ht, Nat.succ_mul, add_comm]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add (small _) ih)

lemma small [Finite V] (bound : ∀ t, (bag t).ncard ≤ w)
    (inj : ∀ t ∉ del, ∀ u ∉ del, slot t = slot u → t = u)
    (i : Fin (n+1)) : (newBag bag del slot Z i).ncard ≤ (del.card + 1) * w := by
  obtain ⟨S, hs, sub⟩ := contributors del slot inj i
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
  apply le_trans _ ((union_bound bag bound S).trans (Nat.mul_le_mul_right w hs))
  refine Set.ncard_le_ncard ?_
  rintro _ ⟨x, ⟨t, hx, ht⟩, rfl⟩
  exact ⟨t, sub t ht, hx⟩

/-- Even a one-site perimeter is connected. -/
lemma rim_connected (n : ℕ) : (rim n).Connected := by
  apply (connected_iff_exists_forall_reachable _).mpr
  refine ⟨0, ?_⟩
  intro i
  induction i using Fin.induction with
  | zero => exact .rfl
  | succ i ih =>
    have e : (rim n).Adj i.castSucc i.succ := by
      exact ⟨by intro h; have := congrArg Fin.val h; simp at this, .inl (.inl rfl)⟩
    exact ih.trans e.reachable

/-- A vertex from a dropped bag is in all positions, so its new
occurrences form the entire perimeter. -/
lemma everywhere {x : ↥(Zᶜ)} {t : U} (ht : t ∈ del) (hx : x.val ∈ bag t) :
    Occurs (newBag bag del slot Z) x := by
  let M := {i | x ∈ newBag bag del slot Z i}
  let f : rim n →g (rim n).induce M :=
    ⟨fun i => ⟨i, t, hx, .inl ht⟩, fun {_ _} e => e⟩
  exact (rim_connected n).map f (fun i => ⟨i.val, Subtype.ext rfl⟩)

/-- Occurrences not using a dropped bag remain connected because
each old adjacency between remaining positions survives. -/
theorem occurs {M : SimpleGraph U} {x : ↥(Zᶜ)}
    (carry : ∀ t ∉ del, ∀ u ∉ del, M.Adj t u → (rim n).Adj (slot t) (slot u))
    (old : (M.induce {t | x.val ∈ bag t}).Connected) : Occurs (newBag bag del slot Z) x := by
  by_cases he : ∃ t ∈ del, x.val ∈ bag t
  · obtain ⟨t, ht, hx⟩ := he
    exact everywhere bag del slot Z ht hx
  let A := {t | x.val ∈ bag t}
  let B := {i | x ∈ newBag bag del slot Z i}
  have live (t : A) : t.val ∉ del := fun h => he ⟨_, h, t.property⟩
  let f : M.induce A →g (rim n).induce B :=
    ⟨fun t => ⟨slot t, site bag del slot Z _ t.property⟩,
      fun {t u} e => carry t (live t) u (live u) e⟩
  apply old.map f
  intro i
  obtain ⟨t, hx, h⟩ := i.property
  exact ⟨⟨t, hx⟩, Subtype.ext (h.resolve_left (fun ht => he ⟨t, ht, hx⟩))⟩

#print axioms site
#print axioms contributors
#print axioms union_bound
#print axioms small
#print axioms rim_connected
#print axioms everywhere
#print axioms occurs

end GNRS.Vortex.Repair
