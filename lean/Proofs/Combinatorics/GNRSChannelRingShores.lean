import Proofs.Combinatorics.GNRSTilesRow

/-!
# Tracking the two horizontal sides of a row of tiles

Inside a glued row the two horizontal sides meet a vertical
seam only at its two corners. Thus paths avoiding the horizontal
sides tile by tile still avoid them when read across a whole row.
-/

namespace GNRS.Tiles
open SimpleGraph Set Disc List Depth Depth.Strip

variable {V : Type*} {G H : SimpleGraph V}
  {L W U O X Y M : List V} {a b c d e f v : V} {S T : Set V} {F : Set (List V)}

/-- The lower and upper sides, including all corner positions. -/
def shores (a : V) (U : List V) (b c : V) (O : List V) (d : V) : Set V :=
  nodes (Depth.segment a U b) ∪ nodes (Depth.segment c O d)

theorem mem_shores : v ∈ shores a U b c O d ↔
    v = a ∨ v ∈ U ∨ v = b ∨ v = c ∨ v ∈ O ∨ v = d := by
  simp [shores,Depth.segment,or_assoc]
  tauto

theorem shores_sub : shores a U b c O d ⊆ nodes (four a U b W c O d L) := by
  intro z hz
  rw [mem_shores] at hz
  simp only [mem_nodes,four,List.mem_cons,List.mem_append]
  tauto

theorem shores_join :
    shores a (U ++ b :: X) e f (Y ++ c :: O) d =
      shores a U b c O d ∪ shores b X e f Y c := by
  ext z
  simp only [Set.mem_union,mem_shores,List.mem_append,List.mem_cons]
  tauto

theorem shores_close :
    nodes (two a U b X) ∪ nodes (two c O d Y) =
      shores a U b c O d ∪ shores b X a d Y c := by
  ext z
  simp only [Set.mem_union,mem_shores,mem_nodes,two,List.mem_append,List.mem_cons]
  tauto

/-- Exact common positions between the horizontal sides and the
right seam. -/
theorem shores_right (nd : (four a U b W c O d L).Nodup)
    (h : v ∈ shores a U b c O d) (m : v ∈ nodes (Depth.segment b W c)) :
    v = b ∨ v = c := by
  have n : ((a :: U) ++ (Depth.segment b W c ++ (O ++ d :: L))).Nodup := by
    simpa [Depth.segment,four] using nd
  by_contra! bad
  have left : v ∉ a :: U := fun t => n.disjoint t (List.mem_append_left _ m)
  have right : v ∉ O ++ d :: L :=
    fun t => n.of_append_right.disjoint m t
  rw [mem_shores] at h
  simp only [List.mem_cons,List.mem_append] at left right
  tauto

theorem shores_left (nd : (four a U b W c O d L).Nodup)
    (h : v ∈ shores a U b c O d) (m : v ∈ nodes (Depth.segment d L a)) :
    v = d ∨ v = a := by
  have rot : four a U b W c O d L ~r four c O d L a U b W := by
    simpa [four] using (List.isRotated_append (l := a :: (U ++ b :: W))
      (l' := c :: (O ++ d :: L)))
  exact shores_right (rot.nodup_iff.mp nd) h.symm m

/-- Compatibility of two boundary subsets on the identified sites.
It is preserved when a path uses some of the same seam as a
horizontal side, provided it misses its own tile's boundary subset. -/
structure Agree (S T A B : Set V) : Prop where
  old : A ∩ T ⊆ B
  fresh : B ∩ S ⊆ A

theorem Agree.avoid {A B P Q : Set V} (h : Agree S T A B) (p : P ⊆ S) (q : Q ⊆ T)
    (left : Disjoint P A) (right : Disjoint Q B) : Disjoint (P ∪ Q) (A ∪ B) := by
  apply Set.disjoint_left.mpr
  rintro z (m|m) (t|t)
  · exact Set.disjoint_left.mp left m t
  · exact Set.disjoint_left.mp left m (h.fresh ⟨t,p m⟩)
  · exact Set.disjoint_left.mp right m (h.old ⟨t,q m⟩)
  exact Set.disjoint_left.mp right m t

theorem Agree.old_avoid {A B P : Set V} (h : Agree S T A B) (p : P ⊆ S)
    (left : Disjoint P A) : Disjoint P (A ∪ B) := by
  simpa using h.avoid p (Set.empty_subset T) left (by simp)

theorem agree_join (A : Row G S a U b W c O d L)
    (D : Disc.Patch H T (four b X e M f Y c W.reverse) F)
    (meet : S ∩ T = nodes (Depth.segment b W c)) :
    Agree S T (shores a U b c O d) (shores b X e f Y c) := by
  constructor
  · rintro v ⟨m,t⟩
    have h := shores_right A.nd m (meet.subset ⟨A.inside (shores_sub m),t⟩)
    rw [mem_shores]
    tauto
  rintro v ⟨m,t⟩
  have u := meet.subset (show v ∈ S ∩ T from ⟨t,D.inside (shores_sub m)⟩)
  have h := shores_left D.nd m (by rw [← Strip.reverse,nodes_reverse]; exact u)
  rw [mem_shores]
  tauto

theorem agree_close (A : Row G S a U b W c O d L)
    (D : Disc.Patch H T (four b X a L.reverse d Y c W.reverse) F)
    (meet : S ∩ T = nodes (Depth.segment b W c) ∪ nodes (Depth.segment d L a)) :
    Agree S T (shores a U b c O d) (shores b X a d Y c) := by
  constructor
  · rintro v ⟨m,t⟩
    rw [mem_shores]
    rcases meet.subset (show v ∈ S ∩ T from ⟨A.inside (shores_sub m),t⟩) with u|u
    · have := shores_right A.nd m u
      tauto
    have := shores_left A.nd m u
    tauto
  rintro v ⟨m,t⟩
  rw [mem_shores]
  rcases meet.subset (show v ∈ S ∩ T from ⟨t,D.inside (shores_sub m)⟩) with u|u
  · have := shores_left D.nd m (by rw [← Strip.reverse,nodes_reverse]; exact u)
    tauto
  have := shores_right D.nd m (by rw [← Strip.reverse,nodes_reverse]; exact u)
  tauto

#print axioms mem_shores
#print axioms shores_sub
#print axioms shores_join
#print axioms shores_close
#print axioms shores_right
#print axioms shores_left
#print axioms Agree.avoid
#print axioms Agree.old_avoid
#print axioms agree_join
#print axioms agree_close

end GNRS.Tiles
