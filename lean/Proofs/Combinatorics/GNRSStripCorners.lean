import Proofs.Combinatorics.GNRSStripCut

/-!
# Reading a strip boundary at the two cuts

In the normalized orientation a,b are the selected upper corners,
r,c the lower ones in the same left-to-right order. Read the lower
bank backwards when forming the local disk. The open intervals W
and N are discarded. X and Y will be the new side paths.
-/

noncomputable section
namespace GNRS.Strip
open SimpleGraph Disc Set List

variable {V : Type*} {G : SimpleGraph V} {K A : Set V}
    {a c x : V} {W O P Q X Y : List V}

/-- Four corners in clockwise order, with the open intervals
separating them. W lies to the right, N lies to the left. -/
structure Corners (V : Type*) where
  a : V
  U : List V
  b : V
  W : List V
  c : V
  O : List V
  r : V
  N : List V

lemma terminal_off (nd : (a :: (W ++ c :: O)).Nodup)
    (m : x ∈ nodes W ∪ nodes O) : x ≠ a ∧ x ≠ c := by
  obtain ⟨na,nd⟩ := List.nodup_cons.mp nd
  constructor
  · rintro rfl
    exact na (List.mem_append.mpr (m.imp_right (List.mem_cons_of_mem _)))
  rintro rfl
  rcases m with w|o
  · exact nd.disjoint w List.mem_cons_self
  exact (List.nodup_cons.mp (nd.sublist (List.sublist_append_right ..))).1 o

namespace Corners
variable (d : Corners V)

def rim := Depth.Strip.four d.a d.U d.b d.W d.c d.O d.r d.N
def seams := nodes (Depth.segment d.a d.U d.b) ∪ nodes (Depth.segment d.c d.O d.r)
def fronts (X Y : List V) := nodes (Depth.segment d.b X d.c) ∪ nodes (Depth.segment d.r Y d.a)
def patch (X Y : List V) := Depth.Strip.four d.a d.U d.b X d.c d.O d.r Y

/-- The complementary arc at each cut. -/
def firstArc := d.O ++ d.r :: (d.N ++ d.a :: d.U)
def secondArc (P : List V) := d.U ++ P ++ d.O
def middle (G : SimpleGraph V) (K : Set V) (P : List V) := retain G K P d.firstArc
def final (G : SimpleGraph V) (K : Set V) (P Q : List V) :=
  retain G (d.middle G K P) Q (d.secondArc P)

lemma first_rotation : d.rim ~r (d.b :: (d.W ++ d.c :: d.firstArc)) := by
  simpa [rim,Depth.Strip.four,firstArc] using
    (List.isRotated_append (l := d.a :: d.U) (l' := d.b :: (d.W ++ d.c :: (d.O ++ d.r :: d.N))))

lemma second_rotation (P : List V) :
    (P ++ d.firstArc) ~r (d.r :: (d.N ++ d.a :: d.secondArc P)) := by
  simpa [firstArc,secondArc] using
    (List.isRotated_append (l := P ++ d.O) (l' := d.r :: (d.N ++ d.a :: d.U)))

lemma final_rotation (X Y : List V) :
    (Depth.segment d.r Y d.a ++ d.secondArc (Depth.segment d.b X d.c)) ~r d.patch X Y := by
  simpa [Depth.segment,secondArc,patch,Depth.Strip.four] using
    (List.isRotated_append (l := d.r :: Y) (l' := d.a :: (d.U ++ d.b :: (X ++ d.c :: d.O))))

lemma rim_nodes : nodes d.rim = d.seams ∪ (nodes d.W ∪ nodes d.N) := by
  ext v
  simp only [rim,seams,Depth.Strip.four,Depth.segment,mem_nodes,mem_union,
    List.mem_append,List.mem_cons,List.not_mem_nil,or_false]
  tauto

lemma patch_nodes (X Y : List V) : nodes (d.patch X Y) = d.seams ∪ d.fronts X Y := by
  ext v
  simp only [patch,seams,fronts,Depth.Strip.four,Depth.segment,mem_nodes,mem_union,
    List.mem_append,List.mem_cons,List.not_mem_nil,or_false]
  tauto

lemma old_order : d.rim ~r (d.r :: (d.N ++ d.a :: d.secondArc (Depth.segment d.b d.W d.c))) :=
  d.first_rotation.trans (by simpa [Depth.segment] using d.second_rotation (Depth.segment d.b d.W d.c))

lemma first_r : d.r ∈ nodes d.firstArc :=
  List.mem_append_right _ List.mem_cons_self

lemma first_n : nodes d.N ⊆ nodes d.firstArc := fun _ t =>
  List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ t))

/-- The two old arcs traversed during the second cut differ
only at P. An old terminal away from P was an old rim point. -/
lemma second_old (t : x ∈ nodes d.N ∪ nodes (d.secondArc P)) (np : x ∉ P) :
    x ∈ nodes d.N ∪ nodes (d.secondArc (Depth.segment d.b d.W d.c)) := by
  simp only [mem_union,mem_nodes,secondArc,List.mem_append,np,or_false] at t ⊢
  exact t.imp_right (fun v => v.imp_left Or.inl)

end Corners
#print axioms Corners
#print axioms terminal_off
#print axioms Corners.rim
#print axioms Corners.seams
#print axioms Corners.fronts
#print axioms Corners.patch
#print axioms Corners.firstArc
#print axioms Corners.secondArc
#print axioms Corners.middle
#print axioms Corners.final
#print axioms Corners.first_rotation
#print axioms Corners.second_rotation
#print axioms Corners.final_rotation
#print axioms Corners.rim_nodes
#print axioms Corners.patch_nodes
#print axioms Corners.old_order
#print axioms Corners.first_r
#print axioms Corners.first_n
#print axioms Corners.second_old
end GNRS.Strip
