module

public import Proofs.Combinatorics.GNRSDepthSurgery
public import Proofs.Combinatorics.GNRSDepthReorder
public import Proofs.Combinatorics.GNRSDiscGlue

/-!
# Attaching a rectangle along a single seam

Use the two paths complementary to the seam as the new boundary.
Their interiors are nonempty. The seam itself may consist of just
an edge, in which case a rule for nonempty ear interiors would
not suffice. Count shared labels once when proving simplicity.
-/

@[expose] public section

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph List Disc Depth Depth.Strip

universe u
variable {V : Type u} {G H : SimpleGraph V}
  {L M N W U O A B C D X Y : List V} {a b c d x y e f : V}
  {S T : Set V} {F : Set (List V)}

/-- The gluing path runs in opposite directions on the two tiles. -/
theorem opposite :
    Along (Depth.segment b W.reverse a) = Along (Depth.segment a W b) := by
  funext x y
  exact propext line_reverse

/-- Single-arc sewing, including a seam with no internal vertices. -/
theorem seam [Finite V] (old : (two a W b O).Nodup)
    (disk : (two a U b W.reverse).Nodup)
    (left : nodes (two a W b O) ⊆ S) (right : nodes (two a U b W.reverse) ⊆ T)
    (both : S ∩ T = nodes (Depth.segment a W b)) (first : 0 < O.length)
    (second : 0 < U.length) :
    (two a U b O).Nodup ∧
    Sewing S T {two a W b O} {two a U b O} (two a U b W.reverse) 1 := by
  have nd : (two a U b O).Nodup := by
    apply splice old disk left right (A := Depth.segment a W b) (C := []) (by simpa using both)
    intro x
    simp only [two,Depth.segment,count_cons,count_append,count_reverse,count_nil]
    omega
  have join : Exchange {two a W b O} {two a U b O} (two a U b W.reverse)
      (Along (Depth.segment a W b)) (Along (Depth.segment b O a)) (Along (Depth.segment a U b)) := by
    have inc := (Strip.cycle disk (by simp [two]; omega)).flip
    rw [opposite] at inc
    exact ⟨Strip.cycle old (by simp [two]; omega),inc,
      (Strip.cycle nd (by simp [two]; omega)).flip⟩
  refine ⟨nd,?_,?_,fun _ _ => join.change_iff,?_⟩
  · rw [both]
    exact ⟨a,mem_cons_self⟩
  · intro x xs xt
    obtain ⟨y,h⟩ := Along.incident segment_length
      (mem_nodes.mp (both.subset (show x ∈ S ∩ T from ⟨xs,xt⟩)))
    exact ⟨y,join.shared.mpr h⟩
  have eq : {p : V × V | Rim {two a W b O} p.1 p.2 ∧ Border (two a U b W.reverse) p.1 p.2} =
      alongDarts (Depth.segment a W b) := by
    ext
    exact join.shared
  rw [eq,both]
  have simple : (Depth.segment a W b ++ O).Nodup := by simpa [Depth.segment,two] using old
  exact Along.count (nodup_append'.mp simple).1 (by simp [Depth.segment])

end GNRS.Tiles
