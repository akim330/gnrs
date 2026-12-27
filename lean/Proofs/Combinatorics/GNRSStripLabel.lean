import Proofs.Combinatorics.GNRSStripMarks

/-!
# Labelling the four corners of a window

Select two strictly internal columns. Their pins are the corners.
Every bar between the left extreme and the left corner column
brackets the leftmost upper pin in the old left arc. The analogous
order holds at the right end. This uses the whole perimeter blocks,
including extra vertices between the pins.
-/

noncomputable section
namespace GNRS.Strip
open SimpleGraph Disc Set List

variable {V : Type*} {G : SimpleGraph V} {S R : Set V} {p w h k : ℕ}
    {M : Belt G S p w h k} {l i j r : ℕ}

/-- The local perimeter runs from column l through column r,
including both ends. The internal columns i,j are used as seeds. -/
structure Label (m : Marks M R) (l i j r : ℕ) (d : Corners V) : Prop where
  order : l < i ∧ i < j ∧ j < r ∧ r < w
  rim : d.rim ~r m.rim l (r+1)
  a : d.a = m.pin true i
  b : d.b = m.pin true j
  c : d.c = m.pin false j
  low : d.r = m.pin false i
  upper : ∃ X Y, arc (m.block true) l (r+1) = X ++ Depth.segment d.a d.U d.b ++ Y
  lower : ∃ X Y, arc (m.block false) l (r+1) = X ++ Depth.segment d.r d.O.reverse d.c ++ Y
  mid : d.seams ⊆ nodes (m.rim i (j+1))
  left : ∀ x, l < x → x < i → [m.pin false x,m.pin true l,m.pin true x] <+ d.N
  right : ∀ x, j < x → x < r → [m.pin true x,m.pin true r,m.pin false x] <+ d.W

/-- Reversing the second bank gives the local disk order for
either twisting of the ambient transaction. -/
theorem Marks.label (m : Marks M R) (li : l < i) (ij : i < j) (jr : j < r) (rw : r < w) :
    ∃ d, Label m l i j r d := by
  have split (s : Bool) := between_pins li.le ij (show j < r+1 by omega)
    (m.point s (i := i) (by omega)) (m.point s (i := j) (by omega))
  obtain ⟨A,U,C,top,al,cr,u⟩ := split true
  obtain ⟨B,O,D,bot,bl,dr,o⟩ := split false
  let d : Corners V := ⟨m.pin true i,U,m.pin true j,C ++ D.reverse,
    m.pin false j,O.reverse,m.pin false i,B.reverse ++ A⟩
  refine ⟨d,⟨li,ij,jr,rw⟩,?_,rfl,rfl,rfl,rfl,⟨A,C,top⟩,⟨B,D,?_⟩,?_,?_,?_⟩
  · rw [Marks.rim,top,bot]
    let H := Depth.segment (m.pin true i) U (m.pin true j) ++ C ++
      D.reverse ++ Depth.segment (m.pin false j) O.reverse (m.pin false i) ++ B.reverse
    simpa [d,Corners.rim,Depth.Strip.four,H,Depth.segment] using
      (List.isRotated_append (l := H) (l' := A))
  · simpa [d] using bot
  · rintro x (hx|hx)
    · exact List.mem_append_left _ (u hx)
    have e : Depth.segment d.c d.O d.r = (Depth.segment d.r O d.c).reverse := by
      simp [d,Depth.segment]
    rw [e] at hx
    exact List.mem_append_right _ (List.mem_reverse.mpr (o (List.mem_reverse.mp hx)))
  · intro x lx xi
    have q : m.pin false x ∈ B :=
      bl.subset (arc_mem.mpr ⟨x,lx.le,xi,m.point _ (by omega)⟩)
    have t := arc_pair le_rfl lx xi (m.point true (i := l) (by omega))
      (m.point true (i := x) (by omega))
    exact (List.singleton_sublist.mpr (List.mem_reverse.mpr q)).append (t.trans al)
  intro x jx xr
  have q : m.pin false x ∈ D :=
    dr.subset (arc_mem.mpr ⟨x,jx,by omega,m.point _ (by omega)⟩)
  have t := arc_pair (show j+1 ≤ x from jx) xr (show r < r+1 by omega)
    (m.point true (i := x) (by omega)) (m.point true rw)
  exact (t.trans cr).append (List.singleton_sublist.mpr (List.mem_reverse.mpr q))

#print axioms Label
#print axioms Marks.label
end GNRS.Strip
