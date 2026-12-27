import Proofs.Combinatorics.GNRSDiscExterior

/-!
# A side inherits the hypotheses of the disk theorem

Separate the possibilities according to how many of the four
terminals occur on the splitting path. Each link between nonconsecutive
path vertices has a genuine interior because the path is induced.
-/

noncomputable section
namespace GNRS.Disc.Side
open SimpleGraph Set List

variable {V : Type*} [Finite V] {G : SimpleGraph V} {S D A B : Set V} {a c x y z t : V}
  {L P O : List V} (h : Side G S L a c P O D)
include h

lemma blocked (order : [x,y,z,t] <+ P ++ O)
    (p : Cross G (nodes P ∪ D) (nodes (P ++ O)) x y z t A B) : False := by
  have r : nodes P ⊆ nodes (P ++ O) := by rw [nodes_append]; exact subset_union_left
  have off : ∀ u ∈ O, u ∉ nodes P := fun _ hu => (h.outside (h.arc hu)).2
  rcases split_four order with four | ⟨three,ot⟩ | ⟨two,arc⟩ | ⟨xp,one⟩ | zero
  · have xyz : [x,y,z] <+ P := (show [x,y,z] <+ [x,y,z,t] by simp).trans four
    have yzt := List.sublist_of_cons_sublist four
    obtain ⟨U,s,u⟩ := p.ac.opened r (h.chord.induced xyz)
    obtain ⟨W,k,w⟩ := p.bd.opened r (h.chord.induced yzt)
    exact h.no_four four (s.trans (interior p.left)) (k.trans (interior p.right)) u w
      (p.apart.mono (s.trans sdiff_subset) (k.trans sdiff_subset))
  · obtain ⟨U,s,u⟩ := p.ac.opened r (h.chord.induced three)
    obtain ⟨W,k,w,wt,yw⟩ := p.bd.leg r p.fourth (off _ ot)
    exact h.no_three three (s.trans (interior p.left)) (k.trans (interior p.right)) u w
      (p.apart.mono (s.trans sdiff_subset) (k.trans sdiff_subset)) yw wt ot
  · obtain ⟨U,s,u,uz,xu⟩ := p.ac.leg r p.third (off _ (arc.subset (by simp)))
    obtain ⟨W,k,w,wt,yw⟩ := p.bd.leg r p.fourth (off _ (arc.subset (by simp)))
    exact h.no_two two arc (s.trans (interior p.left)) (k.trans (interior p.right)) u w
      (p.apart.mono (s.trans sdiff_subset) (k.trans sdiff_subset)) uz wt xu yw
  · exact h.no_one xp one p
  · exact h.no_zero zero p

theorem inherit_clear : Clear G (nodes P ∪ D) (P ++ O) := by
  intro x y z t order p
  obtain ⟨_,_,_,_,_,_,o,q⟩ := p.trim order h.nd
  exact h.blocked o q

/-- All exterior neighbors of a new interior vertex are retained.
The boundary grows only by vertices of the splitting path. -/
theorem inherit_robust (old : nodes L ∩ D ⊆ nodes O)
    (closed : ∀ u ∈ D, ∀ v ∈ S, G.Adj u v → v ∈ nodes P ∪ D) :
    Robust G (nodes P ∪ D) (nodes (P ++ O)) := by
  intro A sub n
  rw [nodes_append] at sub
  have d : A ⊆ D := fun _ hx =>
    (sub hx).1.resolve_left (fun k => (sub hx).2 (.inl k))
  have away : A ⊆ S \ nodes L := fun _ hx =>
    ⟨(h.outside (d hx)).1,fun k => (sub hx).2 (.inr (old ⟨k,d hx⟩))⟩
  refine (h.robust A away n).trans_le (ncard_le_ncard ?_)
  rintro x ⟨⟨sx,nx⟩,u,hu,e⟩
  exact ⟨⟨closed u (d hu) x sx e.symm,nx⟩,u,hu,e⟩

#print axioms blocked
#print axioms inherit_clear
#print axioms inherit_robust
end GNRS.Disc.Side
