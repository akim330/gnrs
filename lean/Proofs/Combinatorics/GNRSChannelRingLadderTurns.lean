import Proofs.Combinatorics.GNRSChannelRingTraversal

/-!
# A traversal with either exposed flank of a strip on the lower side

Rotate the ladder to begin at either of its two exposed flanks.
Reflection then supplies both directions along each flank.
The three operations preserve the original completed tile graph.
-/

namespace GNRS.Tiles.Ladder
open SimpleGraph Set Disc List Depth.Strip
open GNRS.Strip (Corners)

variable {V : Type*} [Finite V] {G : SimpleGraph V} {S : Set V}
  {c : Corners V} {q l r : ℕ} {pin : Bool → ℕ → V} {bar : ℕ → Set V}

omit [Finite V] in
theorem far_turn : c.rim ~r four c.r c.N c.a c.U c.b c.W c.c c.O := by
  simpa [Corners.rim,four] using
    (List.isRotated_append (l := c.a :: (c.U ++ c.b :: (c.W ++ c.c :: c.O))) (l' := c.r :: c.N))

variable (h : Ladder G S c l r pin bar) (p : ℕ → ℕ)
  (valid : ∀ i ≤ q, l < p i ∧ p i < r)
  (inj : ∀ i ≤ q, ∀ j ≤ q, i ≠ j → p i ≠ p j)

include h valid inj

theorem right_out :
    ∃ P : Traversal G S c.b c.W c.c c.O c.r c.N c.a c.U q
        (pin true ∘ p) (pin false ∘ p), P.Tight := by
  obtain ⟨F,f,B,a,b,s⟩ := h.forward (x := pin true ∘ p) (y := pin false ∘ p) p
    valid inj (.inl turn) rfl rfl (fun _ _ => rfl) (fun _ _ => rfl)
  exact ⟨⟨⟨F,f⟩,B,fun i _ m => (s i m).2⟩,a,b⟩

theorem left_out :
    ∃ P : Traversal G S c.r c.N c.a c.U c.b c.W c.c c.O q
        (pin false ∘ p) (pin true ∘ p), P.Tight := by
  obtain ⟨F,f,B,a,b,s⟩ := h.backward (x := pin false ∘ p) (y := pin true ∘ p) p
    valid inj (.inl far_turn) rfl rfl (fun _ _ => rfl) (fun _ _ => rfl)
  refine ⟨⟨⟨F,f⟩,B,?_⟩,a,b⟩
  intro i _ m
  rw [shores,Set.union_comm]
  exact (s i m).2

theorem right_in :
    ∃ P : Traversal G S c.c c.W.reverse c.b c.U.reverse c.a c.N.reverse c.r c.O.reverse q
        (pin false ∘ p) (pin true ∘ p), P.Tight := by
  obtain ⟨P,t⟩ := h.right_out p valid inj
  obtain ⟨Q,r,_⟩ := P.flip
  exact ⟨Q,r t⟩

theorem left_in :
    ∃ P : Traversal G S c.a c.N.reverse c.r c.O.reverse c.c c.W.reverse c.b c.U.reverse q
        (pin true ∘ p) (pin false ∘ p), P.Tight := by
  obtain ⟨P,t⟩ := h.left_out p valid inj
  obtain ⟨Q,r,_⟩ := P.flip
  exact ⟨Q,r t⟩

#print axioms far_turn
#print axioms left_out
#print axioms right_out
#print axioms left_in
#print axioms right_in
end GNRS.Tiles.Ladder
