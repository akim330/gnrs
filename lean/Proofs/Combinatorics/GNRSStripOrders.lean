import Proofs.Combinatorics.GNRSStripChoose
import Proofs.Combinatorics.GNRSDepthReorder

/-!
# Reading the old perimeter after choosing a strip

Restore all unused blocks at either end. In the single-wheel
case the old order then agrees with either the flat or twisted
surgery order. When the wheels are distinct use either direction
on the second one. In particular no mark is dropped when writing
out the nonempty portions of the remaining perimeters.
-/

noncomputable section
namespace GNRS.Strip
open SimpleGraph Disc Flat Set List Depth.Surface

variable {V : Type*} {G : SimpleGraph V} {S R : Set V}
  {p w h k t l x r : ℕ} {M : Belt G S p w h k} {m : Marks M R}
  {Z : Finset V} {d : Corners V} {A T : Set V} {X Y : List V}
  {F : Set (List V)} {L Q : List V}

namespace Chosen
variable (u : Chosen m t l x r Z d A T X Y F)
include u

lemma extend (e : Bool) (h : ∃ I J, arc (m.block e) l (r+1) = I ++ Q ++ J) :
    ∃ I J, arc (m.block e) 0 w = I ++ Q ++ J ∧ 0 < I.length ∧ 0 < J.length := by
  obtain ⟨I,J,eq⟩ := h
  have lo := u.initial
  have hi := u.final
  have b := u.label.order
  have first : m.pin e 0 ∈ arc (m.block e) 0 l :=
    arc_mem.mpr ⟨0,le_rfl,lo,m.point e (by omega)⟩
  have last : m.pin e (r+1) ∈ arc (m.block e) (r+1) w :=
    arc_mem.mpr ⟨r+1,le_rfl,hi,m.point e hi⟩
  refine ⟨arc (m.block e) 0 l ++ I,J ++ arc (m.block e) (r+1) w,?_,?_,?_⟩
  · rw [← arc_add _ (Nat.zero_le (r+1)) hi.le,← arc_add _ (Nat.zero_le l) (by omega),eq]
    simp only [List.append_assoc]
  · exact List.length_pos_of_mem (List.mem_append_left _ first)
  exact List.length_pos_of_mem (List.mem_append_right _ last)

lemma upper : ∃ I J, arc (m.block true) 0 w = I ++ Depth.segment d.a d.U d.b ++ J ∧
    0 < I.length ∧ 0 < J.length := u.extend true u.label.upper

lemma lower : ∃ I J, arc (m.block false) 0 w = I ++ Depth.segment d.r d.O.reverse d.c ++ J ∧
    0 < I.length ∧ 0 < J.length := u.extend false u.label.lower

lemma back : ∃ I J, (arc (m.block false) 0 w).reverse =
    I ++ Depth.segment d.c d.O d.r ++ J ∧ 0 < I.length ∧ 0 < J.length := by
  obtain ⟨I,J,h,p,q⟩ := u.lower
  exact ⟨J.reverse,I.reverse,by simp [h,Depth.segment],by simpa,by simpa⟩

theorem flat (order : L ~r (arc (m.block true) 0 w ++
    (arc (m.block false) 0 w).reverse)) :
    ∃ M N, Same L (Depth.Strip.four d.a d.U d.b M d.c d.O d.r N) ∧
      0 < M.length ∧ 0 < N.length := by
  obtain ⟨I,J,a,p,q⟩ := u.upper
  obtain ⟨B,C,b,_,_⟩ := u.back
  refine ⟨J ++ B,C ++ I,.inl (order.trans ?_),by simp; omega,by simp; omega⟩
  rw [a,b]
  simpa [Depth.Strip.four,Depth.segment] using
    (List.isRotated_append (l := I)
      (l' := Depth.segment d.a d.U d.b ++ J ++ B ++ Depth.segment d.c d.O d.r ++ C))

theorem twist (order : L ~r (arc (m.block true) 0 w ++ arc (m.block false) 0 w)) :
    ∃ M N, Same L (Depth.Strip.four d.a d.U d.b M d.r d.O.reverse d.c N) ∧
      0 < M.length ∧ 0 < N.length := by
  obtain ⟨I,J,a,p,q⟩ := u.upper
  obtain ⟨B,C,b,_,_⟩ := u.lower
  refine ⟨J ++ B,C ++ I,.inl (order.trans ?_),by simp; omega,by simp; omega⟩
  rw [a,b]
  simpa [Depth.Strip.four,Depth.segment] using
    (List.isRotated_append (l := I)
      (l' := Depth.segment d.a d.U d.b ++ J ++ B ++ Depth.segment d.r d.O.reverse d.c ++ C))

theorem pair {rev : Bool} (first : L ~r arc (m.block true) 0 w)
    (second : Q ~r Channel.read rev (arc (m.block false) 0 w)) :
    ∃ M N, Same L (Depth.Strip.two d.a d.U d.b M) ∧
      Same Q (Depth.Strip.two d.c d.O d.r N) ∧ 0 < M.length ∧ 0 < N.length := by
  have other : Same Q (arc (m.block false) 0 w).reverse := by
    cases rev
    · exact .inr (List.IsRotated.reverse second)
    exact .inl second
  obtain ⟨I,J,a,p,q⟩ := u.upper
  obtain ⟨B,C,b,z,_⟩ := u.back
  refine ⟨J ++ I,C ++ B,.inl (first.trans ?_),other.trans (.inl ?_),
    by simp; omega,by simp; omega⟩
  · rw [a]
    simpa [Depth.Strip.two,Depth.segment] using
      (List.isRotated_append (l := I) (l' := Depth.segment d.a d.U d.b ++ J))
  rw [b]
  simpa [Depth.Strip.two,Depth.segment] using
    (List.isRotated_append (l := B) (l' := Depth.segment d.c d.O d.r ++ C))

#print axioms extend
#print axioms upper
#print axioms lower
#print axioms back
#print axioms flat
#print axioms twist
#print axioms pair
end Chosen
end GNRS.Strip
