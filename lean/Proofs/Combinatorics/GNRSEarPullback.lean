import Proofs.Combinatorics.GNRSEarQuiet
import Proofs.Combinatorics.GNRSEarRendition

/-!
# Pulling a crooked transaction back across one peeled disk

Once the entire replacement path has been cleared, all endpoints
belong to the common open arc O. Its order is unchanged.
-/

noncomputable section
namespace GNRS.Ear
open SimpleGraph Disc Set List

variable {V I : Type*} {G : SimpleGraph V} {S D E Z : Set V} {k t : ℕ}
    {L P W O R : List V} {a c : V} {T : I → Set V}

lemma Subcycle.strip (h : Subcycle L (P ++ O)) (off : Disjoint (nodes P) (nodes L)) :
    Subcycle L O := by
  obtain ⟨Q,r,s⟩ := h
  rw [rotated_nodes r] at off
  obtain ⟨A,B,rfl,u,v⟩ := List.sublist_append_iff.mp s
  cases A with
  | nil => exact ⟨B,r,v⟩
  | cons x xs =>
    exact (Set.disjoint_left.mp off (u.subset List.mem_cons_self)
      (show x ∈ nodes ((x :: xs) ++ B) from List.mem_cons_self)).elim

namespace Peel

lemma pullback (h : Peel G S L a c W O P D E) (rot : R ~r (P ++ O))
    {M : Bend.Family R.length} {U : Bend.Chord R.length → Set V}
    (r : Routes G (nodes P ∪ E) R.get M U) (m : Bend.Crooked M)
    (card : M.card = k) (hk : 0 < k) (off : Disjoint (nodes P) (used M U)) :
    Crooked G S L.get k := by
  have inside : used M U ⊆ E := by
    rintro x ⟨p,hp,t⟩
    exact ((r.route p hp).sub t).resolve_left
      (fun v => Set.disjoint_left.mp off v ⟨p,hp,t⟩)
  apply r.transfer m card hk (rot.nodup_iff.mpr h.next_nd) h.nd h.smaller.1
  · intro x hx
    rw [rot.mem_iff,h.order.mem_iff]
    have out := Set.disjoint_right.mp off hx
    have dw := Set.disjoint_right.mp h.apart (inside hx)
    simp only [List.mem_cons,List.mem_append]
    refine ⟨fun v => .inr (.inr (.inr (v.resolve_left out))),?_⟩
    rintro (rfl|w|rfl|o)
    · exact (out h.chord.start).elim
    · exact (dw (h.left w)).elim
    · exact (out h.chord.finish).elim
    exact .inr o
  intro x hx y hy z hz order
  have sub : nodes [x,y,z] ⊆ used M U := by
    intro u hu
    rcases (show u = x ∨ u = y ∨ u = z by simpa using hu) with rfl|rfl|rfl <;> assumption
  have keep := (order.rotated rot).strip (off.mono_right sub)
  have o : O <+ a :: (W ++ c :: O) :=
    (List.sublist_append_of_sublist_right ((List.Sublist.refl O).cons c)).cons a
  exact (keep.grow o).rotated h.order.symm

/-- It suffices to find one protected interval surrounding the
replacement path, with enough spanning buffers in the reduced graph. -/
theorem lift [Finite V] [Fintype I] (h : Peel G S L a c W O P D E) (hk : 4 ≤ k)
    (rot : R ~r (P ++ O)) (q : Quiet G (nodes P ∪ E) R.get t Z)
    (size : 2 * k + 2 ≤ Fintype.card I) (b : Buffers G T)
    (apart : ∀ i j, i ≠ j → Disjoint (T i) (T j)) (sub : ∀ i, T i ⊆ nodes P ∪ E)
    (region : ∀ i, T i ⊆ Z)
    (span : ∀ i, ∃ a b : Fin R.length, b.val < t ∧ R.get a ∈ T i ∧ R.get b ∈ T i ∧
      ∀ x, R.get x ∈ nodes P → a < x ∧ x < b)
    (new : Crooked G (nodes P ∪ E) (P ++ O).get k) :
    Crooked G S L.get k := by
  have rim : nodes P ⊆ Set.range R.get := fun _ hx =>
    List.mem_iff_get.mp (rot.mem_iff.mpr (List.mem_append_left _ hx))
  have pos : 0 < k := by omega
  have nd := rot.nodup_iff.mpr h.next_nd
  obtain ⟨_,_,m,card,r,off⟩ := q.avoid (new.rotate pos h.next_nd rot.symm) hk
    nd.injective_get size b apart sub region span rim
  exact h.pullback rot r m card pos off

end Peel

#print axioms Subcycle.strip
#print axioms Peel.pullback
#print axioms Peel.lift
end GNRS.Ear
