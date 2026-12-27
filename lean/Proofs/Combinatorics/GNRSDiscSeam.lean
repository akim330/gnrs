import Proofs.Combinatorics.GNRSDiscFaces

/-!
# Which edges are shared along the split

An edge having both ends on the splitting path is a step of the path.
An old boundary step on either open arc has at least one vertex in
the corresponding bank, even when the arc has just one vertex.
-/

noncomputable section
namespace GNRS.Disc
open SimpleGraph Set List

variable {V : Type*} {G : SimpleGraph V} {S : Set V} {a c x y : V}
  {P O W : List V}

lemma Chord.forward (p : Chord G a c P) (o : [x,y] <+ P) (e : G.Adj x y) :
    Step P x y := by
  obtain ⟨l,r,rfl,_,h⟩ := marked (X := []) (y := x) (Y := [y]) o
  obtain ⟨m,t,rfl⟩ := List.append_of_mem (List.singleton_sublist.mp h)
  cases m with
  | nil => exact ⟨l,t,rfl⟩
  | cons z M =>
    have k : [x,z,y] <+ x :: (z :: M) ++ y :: t := by
      have u : [y] <+ M ++ y :: t :=
        List.sublist_append_of_sublist_right (by simp)
      exact (u.cons_cons z).cons_cons x
    exact (p.induced (List.sublist_append_of_sublist_right k) e).elim

lemma Chord.edge (p : Chord G a c P) (hx : x ∈ P) (hy : y ∈ P) (e : G.Adj x y) :
    Step P x y ∨ Step P y x := by
  rcases pair_or hx hy e.ne with o | o
  · exact .inl (p.forward o e)
  · exact .inr (p.forward o e.symm)

lemma Line.incident (p : Line G a c P) (ne : a ≠ c) (hx : x ∈ P) :
    ∃ y, Step P x y ∨ Step P y x := by
  by_cases k : x = c
  · obtain ⟨y,h⟩ := Step.out (List.mem_reverse.mpr hx) p.reverse.last
      (by rw [k]; exact ne.symm)
    exact ⟨y,.inr (by simpa using h.reverse)⟩
  obtain ⟨y,h⟩ := Step.out hx p.last k
  exact ⟨y,.inl h⟩

lemma Step.middle (h : Step (c :: (O ++ [a])) x y) (ne : O ≠ []) :
    x ∈ O ∨ y ∈ O := by
  let R : V → V → Prop := fun x y => x ∈ O ∨ y ∈ O
  have chain : O.IsChain R := by
    rw [List.isChain_iff_forall_rel_of_append_cons_cons]
    intro u v l r eq
    exact .inl (show u ∈ O by rw [eq]; simp)
  have right : (O ++ [a]).IsChain R := by
    apply chain.append (List.isChain_singleton _)
    intro u hu _ _
    exact .inl (List.mem_of_mem_getLast? hu)
  apply h.rel (R := R)
  cases O with
  | nil => contradiction
  | cons z O => exact List.isChain_cons_cons.mpr ⟨.inr List.mem_cons_self,right⟩

namespace Slice

variable (h : Slice G S a c W O P)
include h

lemma ne : a ≠ c := fun eq => (List.nodup_cons.mp h.frame.nd).1 (by simp [eq])

lemma long : 3 ≤ (P ++ O).length := by
  obtain ⟨M,e⟩ := path_form h.chord.first h.chord.last h.ne
  have pos := List.length_pos_iff.mpr h.second
  simp [e]
  omega

lemma old_long : 3 ≤ (a :: (W ++ c :: O)).length := by
  have pos := List.length_pos_iff.mpr h.second
  simp
  omega

lemma next : Next (P ++ O) x y ↔ Step P x y ∨ Step (c :: (O ++ [a])) x y :=
  next_split h.side.nd h.chord.first h.chord.last h.ne

lemma next_old : Next (a :: (W ++ c :: O)) x y ↔
    Step (a :: (W ++ [c])) x y ∨ Step (c :: (O ++ [a])) x y :=
  next_arcs h.frame.nd

lemma old_right (s : Step (c :: (O ++ [a])) x y) :
    x ∈ bank G (S \ nodes P) (nodes O) ∨ y ∈ bank G (S \ nodes P) (nodes O) :=
  (s.middle h.second).imp (fun k => h.right_sub k) (fun k => h.right_sub k)

lemma old_left (s : Step (a :: (W ++ [c])) x y) :
    x ∈ bank G (S \ nodes P) (nodes W) ∨ y ∈ bank G (S \ nodes P) (nodes W) :=
  (s.middle h.first).imp (fun k => h.left_sub k) (fun k => h.left_sub k)

end Slice

#print axioms Chord.forward
#print axioms Chord.edge
#print axioms Line.incident
#print axioms Step.middle
#print axioms Slice.ne
#print axioms Slice.long
#print axioms Slice.old_long
#print axioms Slice.next
#print axioms Slice.next_old
#print axioms Slice.old_right
#print axioms Slice.old_left
end GNRS.Disc
