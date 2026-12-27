import Proofs.Combinatorics.GNRSEarTwin

/-!
# The two end societies of a long planar transaction

At either end keep all vertices except the middle bars and the
complementary arc of the original rim. Each discarded vertex still
has a connection to that arc outside the end society. The two local
domains may overlap away from their boundary components.
-/

noncomputable section
namespace GNRS.Ear
open SimpleGraph Disc Set List

variable {V : Type*} {G : SimpleGraph V} {S D Z : Set V}
    {L I A J B O C E : List V} {k r : ℕ} {u v a b c d : V}

/-- End data before testing whether the end contains a cross. -/
structure District (G : SimpleGraph V) (S : Set V) (L I O : List V)
    (D Z : Set V) : Prop where
  nd : L.Nodup
  order : L ~r (I ++ O)
  rim : nodes L ⊆ S
  robust : Robust G S (nodes L)
  sub : D ⊆ S
  inside : nodes I ⊆ D
  off : Disjoint D (nodes O)
  exits : Exits G S D (nodes L)
  free : Disjoint D Z

namespace District

variable (h : District G S L I O D Z)
include h

lemma sector (clear : Clear G D I) : Sector G S L I O D :=
  ⟨h.nd,h.order,h.rim,h.robust,h.sub,h.inside,h.off,h.exits,clear⟩

lemma same : D ∩ nodes L ⊆ nodes I := by
  rw [rotated_nodes h.order,nodes_append]
  exact fun _ m => m.2.resolve_right (Set.disjoint_left.mp h.off m.1)

lemma choose (bad : ¬ Clear G D I) : Nonempty (Twin G S L I D) := by
  refine twin ((h.order.nodup_iff.mp h.nd).sublist (List.sublist_append_left ..))
    h.sub ?_ h.same bad
  rw [rotated_nodes h.order,nodes_append]
  exact subset_union_left

end District

lemma opposite (rot : L ~r (I ++ (A ++ J ++ B))) :
    L ~r (J ++ (B ++ I ++ A)) := by
  apply rot.trans
  simpa [List.append_assoc] using (List.isRotated_append (l := I ++ A) (l' := J ++ B))

lemma middle_order (rot : L ~r (I ++ (A ++ J ++ B))) (left : u ∈ I)
    (right : v ∈ J) (m : Ladder G S (nodes L) A B k) (i) :
    Subcycle [u,m.x i,v,m.y i] L := by
  apply Subcycle.rotated _ rot.symm
  exact ⟨_,List.IsRotated.refl _,(List.singleton_sublist.mpr left).append
    (((List.singleton_sublist.mpr (m.left i)).append
      (List.singleton_sublist.mpr right)).append (List.singleton_sublist.mpr (m.right i)))⟩

lemma last_point (rot : L ~r (I ++ (A ++ J ++ B))) (left : [a,b,c,d] <+ I)
    (right : v ∈ J) : Subcycle [a,b,c,d,v] L := by
  apply Subcycle.rotated _ rot.symm
  have m : v ∈ A ++ J ++ B := List.mem_append_left _ (List.mem_append_right _ right)
  exact ⟨_,List.IsRotated.refl _,left.append (List.singleton_sublist.mpr m)⟩

theorem district (nd : L.Nodup) (rim : nodes L ⊆ S) (robust : Robust G S (nodes L))
    (e : Ladder G S (nodes L) C E r) (m : Ladder G S (nodes L) A B k)
    (apart : Disjoint e.tracks m.tracks) (rot : L ~r ((E ++ C) ++ (A ++ J ++ B))) :
    ∃ D, District G S L (E ++ C) (A ++ J ++ B) D m.tracks ∧ e.tracks ⊆ D := by
  let O := A ++ J ++ B
  let D := S \ (nodes O ∪ m.tracks)
  have disjoint : Disjoint (nodes (E ++ C)) (nodes O) :=
    Set.disjoint_left.mpr ((List.nodup_append'.mp (rot.nodup_iff.mp nd)).2.2)
  have old : nodes L = nodes (E ++ C) ∪ nodes O := (rotated_nodes rot).trans nodes_append
  have left : nodes (E ++ C) ⊆ nodes L := subset_union_left.trans old.symm.subset
  have right : nodes O ⊆ nodes L := subset_union_right.trans old.symm.subset
  have middle : m.tracks ∩ nodes L ⊆ nodes O := by
    intro x hx
    rcases m.tracks_rim hx with a|b
    · exact List.mem_append_left _ (List.mem_append_left _ a)
    exact List.mem_append_right _ b
  have inside : nodes (E ++ C) ⊆ D := by
    intro x hx
    have out := Set.disjoint_left.mp disjoint hx
    exact ⟨rim (left hx),fun t => out (t.elim id (fun u => middle ⟨u,left hx⟩))⟩
  refine ⟨D,⟨nd,rot,rim,robust,sdiff_subset,inside,
    Set.disjoint_left.mpr (fun _ d v => d.2 (.inl v)),?_,
    Set.disjoint_left.mpr (fun _ d v => d.2 (.inr v))⟩,?_⟩
  · intro x hx
    have drop : x ∈ nodes O ∪ m.tracks := by_contra fun h => hx.2 ⟨hx.1,h⟩
    rcases drop with o|u
    · exact ⟨x,right o,Via.refl _ hx⟩
    obtain ⟨i,bx⟩ := Set.mem_iUnion.mp u
    have safe : m.bar i ⊆ S \ D := fun _ v =>
      ⟨(m.path i).sub v,fun d => d.2 (.inr (m.support i v))⟩
    exact ⟨m.x i,(m.path i).first,Via.along (m.path i).conn safe bx (m.path i).left⟩
  intro x hx
  refine ⟨e.tracks_sub hx,?_⟩
  rintro (o|u)
  · have t : x ∈ nodes (E ++ C) := List.mem_append.mpr
      (e.tracks_rim ⟨hx,right o⟩).symm
    exact Set.disjoint_left.mp disjoint t o
  exact Set.disjoint_left.mp apart hx u

#print axioms District
#print axioms District.sector
#print axioms District.same
#print axioms District.choose
#print axioms opposite
#print axioms middle_order
#print axioms last_point
#print axioms district
end GNRS.Ear
