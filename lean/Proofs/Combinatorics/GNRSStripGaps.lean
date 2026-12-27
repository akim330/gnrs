import Proofs.Combinatorics.GNRSStripWitness

/-!
# The two opposite gaps in the untwisted order

When the second bank runs in reverse, all pins of every earlier
window lie in the first gap, and all pins of a later window in
the other. This identifies the ends of a bypass in the complete
old rim, with unused rim vertices included.
-/

noncomputable section
namespace GNRS.Strip
open SimpleGraph Disc Flat Set List

variable {V : Type*} {G : SimpleGraph V} {S K R Z : Set V}
    {p w h₀ k n d a c q t : ℕ} {U : Channel G n d} {s : Survey U S K a c}
    {M : Belt G S p w h₀ k} {m : Marks M R} {W : Blocks w q}
    {i j l : Fin q} {A B : List V} {x y : V} {e rev : Bool} {o : Fin n}
    {f : Fin w → Fin n}


variable {Z : Finset V} {d₀ : Corners V} {D T : Set V}
    {v : ℕ} {X Y : List V} {F : Set (List V)}

structure Gaps (m : Marks M R) (W : Blocks w q) (i : Fin q)
    (d : Corners V) (L A B : List V) : Prop where
  order : Depth.Surface.Same L (Depth.Strip.four d.a d.U d.b A d.c d.O d.r B)
  first : 0 < A.length
  second : 0 < B.length
  before : ∀ j < i, ∀ u, Buffered W j u → ∀ e, m.pin e u.val ∈ B
  after : ∀ j, i < j → ∀ u, Buffered W j u → ∀ e, m.pin e u.val ∈ A

namespace Charged
variable (h : Charged m W Z i t v d₀ D T X Y F)
include h

omit h in
lemma edges (e : Bool) (form : ∃ I J, m.face W i e = I ++ A ++ J) :
    ∃ I J, arc (m.block e) 0 w = I ++ A ++ J ∧ 0 < I.length ∧ 0 < J.length ∧
      (∀ j < i, ∀ u, Buffered W j u → m.pin e u.val ∈ I) ∧
      (∀ j, i < j → ∀ u, Buffered W j u → m.pin e u.val ∈ J) := by
  obtain ⟨I,J,eq⟩ := form
  let l := (W.near i).val+1
  let r := (W.far i).val
  have lo : 0 < l := Nat.zero_lt_succ _
  have hi : r < w := (W.far i).isLt
  have small : l ≤ r := W.near_lt _
  have first : m.pin e 0 ∈ arc (m.block e) 0 l :=
    arc_mem.mpr ⟨0,le_rfl,lo,m.point e (by omega)⟩
  have last : m.pin e r ∈ arc (m.block e) r w :=
    arc_mem.mpr ⟨r,le_rfl,hi,m.point e hi⟩
  refine ⟨arc (m.block e) 0 l ++ I,J ++ arc (m.block e) r w,?_,?_,?_,?_,?_⟩
  · change arc (m.block e) l r = _ at eq
    rw [← arc_add _ (Nat.zero_le r) hi.le,← arc_add _ (Nat.zero_le l) small,eq]
    simp only [List.append_assoc]
  · exact List.length_pos_of_mem (List.mem_append_left _ first)
  · exact List.length_pos_of_mem (List.mem_append_right _ last)
  · intro j lt u b
    have x : u.val < (W.near i).val := lt_of_le_of_lt b.2 (W.order lt)
    exact List.mem_append_left _
      (arc_mem.mpr ⟨u.val,by omega,by unfold l; omega,m.point e u.isLt⟩)
  intro j lt u b
  have x : (W.far i).val < u.val := lt_of_lt_of_le (W.order lt) b.1
  exact List.mem_append_right _ (arc_mem.mpr ⟨u.val,x.le,u.isLt,m.point e u.isLt⟩)

theorem gaps {L : List V} (order : L ~r (arc (m.block true) 0 w ++
    (arc (m.block false) 0 w).reverse)) : ∃ A B, Gaps m W i d₀ L A B := by
  have form (e : Bool) : m.face W i e = arc (m.block e) (W.left i-1) (W.right i+1+1) := by
    rw [Marks.face,W.low,W.high]
  have a := h.chosen.label.upper
  have b := h.chosen.label.lower
  rw [← form] at a b
  obtain ⟨I,J,top,p,q,before,after⟩ := edges true a
  obtain ⟨K,L,bot,_,_,left,right⟩ := edges false b
  refine ⟨J ++ L.reverse,K.reverse ++ I,.inl (order.trans ?_),by simp; omega,
    by simp; omega,?_,?_⟩
  · rw [top,bot]
    simpa [Depth.Strip.four,Depth.segment] using
      (List.isRotated_append (l := I) (l' := Depth.segment d₀.a d₀.U d₀.b ++ J ++
        L.reverse ++ Depth.segment d₀.c d₀.O d₀.r ++ K.reverse))
  · intro j t u b e
    cases e
    · exact List.mem_append_left _ (List.mem_reverse.mpr (left j t u b))
    exact List.mem_append_right _ (before j t u b)
  intro j t u b e
  cases e
  · exact List.mem_append_right _ (List.mem_reverse.mpr (right j t u b))
  exact List.mem_append_left _ (after j t u b)

end Charged
#print axioms Gaps
#print axioms Charged.edges
#print axioms Charged.gaps
end GNRS.Strip
