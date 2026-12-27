import Proofs.Combinatorics.GNRSDiscBanks

/-!
# Recursive certificate for a disk with no cross

For a robust society, cut along an induced path until only polygons
remain. Both open arcs are nonempty at every split, so both children
have strictly fewer vertices. Orient the chord oppositely in the two
new rim lists, as required for gluing oriented faces.
-/

noncomputable section
namespace GNRS.Disc
open SimpleGraph Set List

variable {V : Type*} {G : SimpleGraph V} {S : Set V} {L : List V}

/-- A disk decomposition certificate. The two bank sets are canonical
once the chord and orientation are specified. -/
inductive Cuts (G : SimpleGraph V) : Set V → List V → Prop
  | polygon {S : Set V} {L : List V} (nd : L.Nodup) (base : Polygon G S L) : Cuts G S L
  | split {S : Set V} {L : List V} {a c : V} {W O P : List V} (order : L ~r (a :: (W ++ c :: O)))
      (part : Slice G S a c W O P)
      (left : Cuts G (nodes P ∪ bank G (S \ nodes P) (nodes O)) (P ++ O))
      (right : Cuts G (nodes P ∪ bank G (S \ nodes P) (nodes W)) (P.reverse ++ W)) :
      Cuts G S L

variable [Finite V]

/-- The recursive step couples path selection and the inherited
hypotheses, simultaneously for the two orientations. -/
lemma Frame.slice (f : Frame G S L) (h : Choice G S L) :
    ∃ a c W O P, L ~r (a :: (W ++ c :: O)) ∧ Slice G S a c W O P := by
  obtain ⟨a,c,W,O,rot,hw,ho,initial⟩ := h
  have q := f.rotate rot
  have sub : nodes (a :: (W ++ c :: O)) ⊆ insert a (insert c (nodes W ∪ nodes O)) := by
    intro x hx
    simp only [mem_nodes, List.mem_cons, List.mem_append] at hx
    rcases hx with rfl|w|rfl|o
    · exact .inl rfl
    · exact .inr (.inr (.inl w))
    · exact .inr (.inl rfl)
    · exact .inr (.inr (.inr o))
  obtain ⟨P,p,t,u⟩ := stable q.robust sub initial
  exact ⟨a,c,W,O,P,rot,q,hw,ho,p,t,u⟩

/-- The robust form of the two paths theorem, with the embedding
recorded by the recursive list of disk cuts. -/
theorem Frame.cuts (f : Frame G S L) : Cuts G S L := by
  induction k : S.ncard using Nat.strong_induction_on generalizing S L with
  | ind n ih =>
    rcases f.find with base|choice
    · exact .polygon f.nd base
    obtain ⟨a,c,W,O,P,rot,s⟩ := f.slice choice
    refine .split rot s (ih _ ?_ s.right_frame rfl) ?_
    · rw [← k]; exact ncard_lt_ncard s.smaller
    · have smaller := ncard_lt_ncard s.flip.smaller
      have q := s.flip.right_frame
      rw [nodes_reverse] at q smaller
      exact ih _ (smaller.trans_eq k) q rfl

/-- Every finite cross-free society has a compression with a disk
certificate. No lower bound on the number of terminals is needed. -/
theorem Clear.cuts (h : Clear G S L) (nd : L.Nodup) (inside : nodes L ⊆ S) :
    ∃ K, nodes L ⊆ K ∧ K ⊆ S ∧ Small G S K ∧
      Cuts (torso G (S \ K)) K L := by
  obtain ⟨K,r,s,small,robust,clear⟩ := h.compress inside
  exact ⟨K,r,s,small,Frame.cuts ⟨nd,r,clear,robust⟩⟩

#print axioms Frame.slice
#print axioms Frame.cuts
#print axioms Clear.cuts
end GNRS.Disc
