import Proofs.Combinatorics.GNRSStripLocal
import Proofs.Combinatorics.GNRSStripFind

/-!
# Four guards at each end confine the protected region

A connected set starting on a seam and meeting only guards hit by
three specified vertices misses an entire guard at each end. If it
reaches the outer column there, the column can extend it to an old
terminal bracketed by that guard. This would give a cross.
-/

noncomputable section
namespace GNRS.Strip
open SimpleGraph Disc Ear Set List

variable {V : Type*} {G : SimpleGraph V} {D A U : Set V}
    {d : Corners V} {B : Bool × Fin 4 → Set V} {F : Bool → Set V}

namespace Corners
variable (d : Corners V)

/-- True is the right end and false the left. -/
def tip (s : Bool) := if s then d.W else d.N

lemma rotate_tip (s : Bool) : ∃ O, d.rim ~r (d.tip s ++ O) ∧ d.seams ⊆ nodes O := by
  cases s
  · let L := d.secondArc (Depth.segment d.b d.W d.c)
    refine ⟨(d.a :: L) ++ [d.r],d.old_order.trans ?_,?_⟩
    · simpa [tip] using (List.isRotated_append (l := [d.r]) (l' := d.N ++ d.a :: L))
    intro x h
    simp only [seams,L,secondArc,Depth.segment,mem_union,mem_nodes,List.mem_append,
      List.mem_cons,List.not_mem_nil,or_false] at h ⊢
    tauto
  refine ⟨(d.c :: d.firstArc) ++ [d.b],d.first_rotation.trans ?_,?_⟩
  · simpa [tip] using (List.isRotated_append (l := [d.b]) (l' := d.W ++ d.c :: d.firstArc))
  intro x h
  simp only [seams,firstArc,Depth.segment,mem_union,mem_nodes,List.mem_append,
    List.mem_cons,List.not_mem_nil,or_false] at h ⊢
  tauto

end Corners

/-- Each guard brackets some contact of its own extreme column.
Distinct guards need be disjoint only within a single end. -/
structure Guard (G : SimpleGraph V) (D : Set V) (d : Corners V)
    (B : Bool × Fin 4 → Set V) (F : Bool → Set V) : Prop where
  bars : ∀ i, B i ⊆ D
  conn : ∀ i, (G.induce (B i)).Connected
  fringe : ∀ s, F s ⊆ D
  far : ∀ s, (G.induce (F s)).Connected
  separate : ∀ s i j, i ≠ j → Disjoint (B (s,i)) (B (s,j))
  dis : ∀ s i, Disjoint (B (s,i)) (F s)
  order : ∀ s i, ∃ a ∈ B (s,i), ∃ b ∈ B (s,i), ∃ x ∈ F s, [a,x,b] <+ d.tip s

theorem Guard.misses [Finite V] (g : Guard G D d B F)
    (clear : Clear G D d.rim) (sub : A ⊆ D) (conn : (G.induce A).Connected)
    (hit : (A ∩ d.seams).Nonempty) (size : U.ncard ≤ 3)
    (block : ∀ i, (A ∩ B i).Nonempty → (U ∩ B i).Nonempty)
    (s : Bool) : Disjoint A (F s) := by
  obtain ⟨i,free⟩ := Route.untouched (fun i => B (s,i)) (g.separate s) (lt_of_le_of_lt size (by decide))
  have off : Disjoint (B (s,i)) A := by
    apply Set.disjoint_left.mpr
    intro v bv av
    obtain ⟨x,u,b⟩ := block _ ⟨v,av,bv⟩
    exact Set.disjoint_left.mp free b u
  obtain ⟨a,ba,b,bb,x,fx,t⟩ := g.order s i
  obtain ⟨y,ay,h⟩ := hit
  obtain ⟨O,rotation,keep⟩ := d.rotate_tip s
  apply Set.disjoint_left.mpr
  intro v av fv
  have together := induce_union_connected conn.preconnected (g.far s).preconnected ⟨v,av,fv⟩
  exact cannot_exit (clear.rotated rotation) t
    ⟨_,_,g.bars _,union_subset sub (g.fringe s),g.conn _,together,
      Set.disjoint_union_right.mpr ⟨off,g.dis s i⟩,ba,bb,.inr fx,.inl ay⟩ (keep h)

#print axioms Corners.tip
#print axioms Corners.rotate_tip
#print axioms Guard
#print axioms Guard.misses
end GNRS.Strip
