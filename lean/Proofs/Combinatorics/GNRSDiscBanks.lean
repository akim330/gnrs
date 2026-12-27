import Proofs.Combinatorics.GNRSDiscRim

/-!
# The two sides of a stable chord

Classify a vertex off the chord by which old arc it can still reach.
Stability ensures that it reaches at least one, and a connection between
the arcs would cross the chord. This yields disjoint exterior regions,
closed to one another, for the two smaller disk problems.
-/

noncomputable section
namespace GNRS.Disc
open SimpleGraph Set List

variable {V : Type*} {G : SimpleGraph V} {S T : Set V} {a c x y : V}
  {W O P : List V}

/-- Union of the components of S meeting T. -/
def bank (G : SimpleGraph V) (S T : Set V) : Set V :=
  {x | ∃ y ∈ T, Via G S x y}

lemma bank_sub (G : SimpleGraph V) (S T : Set V) : bank G S T ⊆ S := by
  rintro _ ⟨_,_,p⟩
  exact p.start

lemma bank_closed (h : x ∈ bank G S T) (hy : y ∈ S) (e : G.Adj x y) : y ∈ bank G S T := by
  obtain ⟨z,hz,p⟩ := h
  exact ⟨z,hz,(p.symm.step hy e).symm⟩

lemma bank_access (G : SimpleGraph V) (S T : Set V) : Access G (bank G S T) T := by
  rintro x ⟨t,ht,D,s,k,hx,dt⟩
  have sub : D ⊆ bank G S T := fun _ hu => ⟨t,ht,Via.along k s hu dt⟩
  exact ⟨t,ht,Via.along k sub hx dt⟩

/-- The orientation starts at a and proceeds to c through W on the
old rim and through P on the new rim. -/
structure Slice (G : SimpleGraph V) (S : Set V) (a c : V) (W O P : List V) : Prop where
  frame : Frame G S (a :: (W ++ c :: O))
  first : W ≠ []
  second : O ≠ []
  chord : Chord G a c P
  path : nodes P ⊆ S \ (nodes W ∪ nodes O)
  cover : Access G (S \ nodes P) (nodes W ∪ nodes O)

namespace Slice

variable (h : Slice G S a c W O P)
include h

lemma flip : Slice G S c a O W P.reverse := by
  have e : (a :: (W ++ c :: O)) ~r (c :: (O ++ a :: W)) :=
    List.isRotated_append (l := a :: W) (l' := c :: O)
  refine ⟨h.frame.rotate e,h.second,h.first,h.chord.reverse,?_,?_⟩
  · rw [nodes_reverse,Set.union_comm]; exact h.path
  · rw [nodes_reverse,Set.union_comm (nodes O)]; exact h.cover

lemma right_sub : nodes O ⊆ bank G (S \ nodes P) (nodes O) := by
  intro x hx
  have xs := h.frame.inside (show x ∈ nodes (a :: (W ++ c :: O)) by
    simp [mem_nodes.mp hx])
  exact ⟨x,hx,Via.refl G ⟨xs,fun hp => (h.path hp).2 (.inr hx)⟩⟩

lemma left_sub : nodes W ⊆ bank G (S \ nodes P) (nodes W) := by
  simpa only [nodes_reverse] using h.flip.right_sub

lemma apart : Disjoint (bank G (S \ nodes P) (nodes W))
    (bank G (S \ nodes P) (nodes O)) := by
  rw [Set.disjoint_left]
  rintro v ⟨x,hx,px⟩ ⟨y,hy,py⟩
  obtain ⟨B,s,k,bx,by'⟩ := px.symm.trans py
  have order : [a,x,c,y] <+ a :: (W ++ c :: O) :=
    ((List.singleton_sublist.mpr hx).append
      ((List.singleton_sublist.mpr hy).cons_cons c)).cons_cons a
  exact h.frame.clear order ⟨nodes P,B,h.path.trans sdiff_subset,s.trans sdiff_subset,
    h.chord.conn,k,Set.disjoint_left.mpr (fun _ hp hb => (s hb).2 hp),
    h.chord.start,h.chord.finish,bx,by'⟩

lemma all : S = nodes P ∪ (bank G (S \ nodes P) (nodes O) ∪
    bank G (S \ nodes P) (nodes W)) := by
  refine Set.Subset.antisymm ?_ (union_subset (h.path.trans sdiff_subset)
    (union_subset ((bank_sub G _ _).trans sdiff_subset)
      ((bank_sub G _ _).trans sdiff_subset)))
  intro x hx
  by_cases k : x ∈ nodes P
  · exact .inl k
  obtain ⟨y,hy,p⟩ := h.cover x ⟨hx,k⟩
  rcases hy with hw|ho
  · exact .inr (.inr ⟨y,hw,p⟩)
  · exact .inr (.inl ⟨y,ho,p⟩)

omit h in
lemma closed (hx : x ∈ bank G (S \ nodes P) (nodes O)) (hy : y ∈ S) (e : G.Adj x y) :
    y ∈ nodes P ∪ bank G (S \ nodes P) (nodes O) := by
  by_cases hp : y ∈ nodes P
  · exact .inl hp
  exact .inr (bank_closed hx ⟨hy,hp⟩ e)

lemma separate : ¬ Touch G (bank G (S \ nodes P) (nodes O))
    (bank G (S \ nodes P) (nodes W)) := by
  rintro ⟨x,hx,y,hy,e⟩
  exact Set.disjoint_left.mp h.apart hy (bank_closed hx (bank_sub G _ _ hy) e)

lemma side : Side G S (a :: (W ++ c :: O)) a c P O (bank G (S \ nodes P) (nodes O)) :=
  ⟨h.frame.nd,h.frame.clear,h.frame.robust,h.chord,
    (List.sublist_append_right ..).cons_cons a,h.path.trans sdiff_subset,bank_sub G _ _,
    h.right_sub,bank_access G _ _⟩

lemma old : nodes (a :: (W ++ c :: O)) ∩ bank G (S \ nodes P) (nodes O) ⊆ nodes O := by
  rintro v ⟨hv,hb⟩
  have np := (bank_sub G _ _ hb).2
  simp only [mem_nodes,List.mem_cons,List.mem_append] at hv
  rcases hv with rfl|w|rfl|o
  · exact (np h.chord.start).elim
  · exact (Set.disjoint_left.mp h.apart (h.left_sub w) hb).elim
  · exact (np h.chord.finish).elim
  · exact o

lemma right_frame [Finite V] :
    Frame G (nodes P ∪ bank G (S \ nodes P) (nodes O)) (P ++ O) := by
  refine ⟨h.side.nd, ?_, h.side.inherit_clear, h.side.inherit_robust h.old
    (fun _ hu _ hv e => closed hu hv e)⟩
  rw [nodes_append]
  exact union_subset_union Subset.rfl h.right_sub

lemma smaller : nodes P ∪ bank G (S \ nodes P) (nodes O) ⊂ S := by
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil W h.first
  have k := h.left_sub hx
  refine ⟨h.side.sub,?_⟩
  intro back
  obtain ⟨xs,np⟩ := bank_sub G _ _ k
  exact Set.disjoint_left.mp h.apart k ((back xs).resolve_left np)

end Slice

#print axioms bank_sub
#print axioms bank_closed
#print axioms bank_access
#print axioms Slice.flip
#print axioms Slice.right_sub
#print axioms Slice.left_sub
#print axioms Slice.apart
#print axioms Slice.all
#print axioms Slice.closed
#print axioms Slice.separate
#print axioms Slice.side
#print axioms Slice.old
#print axioms Slice.right_frame
#print axioms Slice.smaller
end GNRS.Disc
