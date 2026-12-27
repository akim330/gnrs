import Proofs.Combinatorics.GNRSSteinerPreserve

/-!
# Bounding a visible bag by the excluded minor

If all bag entries are visible then each is represented by a nonempty
connected group and all pairs touch. Such a bag has fewer than `h`
entries. We can therefore create another group meeting them all, using
one geodesic to each witness and one extra point for the root.
-/

noncomputable section
open scoped Classical
namespace GNRS.Steiner
open SimpleGraph Problem Finset

variable {V : Type*} {G : SimpleGraph V} {l : V → V → ℝ}
  {s : Stage V} {S : Set V} {B : Finset ℕ} {d : ℝ} {h : ℕ}

/-- The region sees group `i` across a genuine edge. -/
def Sees (G : SimpleGraph V) (s : Stage V) (S : Set V) (i : ℕ) : Prop :=
  ∃ x ∈ S, ∃ y, G.Adj x y ∧ s.rank y = i

/-- Even before adding the new group, a bag of size at least `h`
would exhibit the forbidden minor. This is the only use of exclusion. -/
theorem Zone.width_lt (Z : Zone G s S B) (F : Frame G h s)
    (ex : ¬ Minor (⊤ : SimpleGraph (Fin h)) G) (all : ∀ i ∈ B, Sees G s S i) :
    B.card < h := by
  by_contra! ge
  obtain ⟨code⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin h) ≤ Fintype.card B by simpa using ge)
  refine ex ⟨fun a => {x | s.rank x = (code a).val}, ?_, ?_, ?_⟩
  · intro a
    have hi := (code a).property
    obtain ⟨_, _, y, _, hy⟩ := all _ hi
    exact (F.linked _ (lt_of_le_of_lt (Nat.zero_le _) (Z.age F hi))).connected ⟨y, hy⟩
  · intro a b ne
    exact Set.disjoint_left.mpr fun _ ha hb =>
      ne (code.injective (Subtype.ext ((Eq.symm ha).trans hb)))
  · intro a b e
    obtain ⟨x, y, hx, hy, adj⟩ := Z.touch F (code a).property (code b).property
      (fun eq => e.ne (code.injective (Subtype.ext eq)))
    exact ⟨x, hx, y, hy, adj⟩

/-- Choose one witness per entry. Including the root rules out the
empty group even when the initial bag is empty. -/
theorem Zone.witnesses (Z : Zone G s S B) (all : ∀ i ∈ B, Sees G s S i) :
    ∃ I : Finset V, I.card ≤ B.card + 1 ∧ I.Nonempty ∧ (∀ x ∈ I, x ∈ S) ∧
      ∀ i ∈ B, Sees G s I i := by
  obtain ⟨o, ho⟩ := Z.ne
  have h (i : B) := all i.val i.property
  unfold Sees at h
  choose w hw he using h
  let I := insert o (univ.image w)
  refine ⟨I, ?_, ⟨o, mem_insert_self _ _⟩, ?_, ?_⟩
  · exact (card_insert_le _ _).trans (Nat.add_le_add_right (card_image_le.trans (by simp)) _)
  · intro x hx
    rcases mem_insert.mp hx with rfl | h'
    · exact ho
    obtain ⟨i, _, rfl⟩ := mem_image.mp h'
    exact hw i
  · intro i hi
    exact ⟨_, mem_insert_of_mem (mem_image_of_mem w (mem_univ (⟨i, hi⟩ : B))), he ⟨i, hi⟩⟩

/-- A new group has boundedly many relevant centers and is connected,
with witnesses adjacent to all entries of the old bag. -/
theorem Zone.skeleton [Fintype V] (Z : Zone G s S B) (F : Frame G h s)
    (hl : Lengths G l) (hd : 0 < d) (all : ∀ i ∈ B, Sees G s S i) :
    ∃ A T c, Fill G l S T d A c ∧ T ⊆ S ∧ A.Nonempty ∧
      (∀ i ∈ B, Sees G s A i) ∧ Area G A ∧ Packed G l h d S T := by
  obtain ⟨I, hi, ⟨o, ho⟩, sub, vis⟩ := Z.witnesses all
  obtain ⟨A, T, c, H, ts, inside, area, packed⟩ :=
    Steiner.skeleton hl hd Z.area (hi.trans (Nat.add_le_add_right (Z.width F) _))
      sub (sub _ ho)
  refine ⟨A, T, c, H, ts, ⟨o, inside _ ho⟩, ?_, area, packed⟩
  intro i hi
  obtain ⟨x, hx, he⟩ := vis i hi
  exact ⟨x, inside _ hx, he⟩

#print axioms Zone.width_lt
#print axioms Zone.witnesses
#print axioms Zone.skeleton

end GNRS.Steiner
