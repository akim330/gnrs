import Proofs.Combinatorics.GNRSTilesTurn

/-!
# A strip spanning two rectangular sectors

Join the actual strip to its two flanking rectangles. This makes
a single disk whose banks lie on the original bare surface. Each
new flank traverses a seam, a side of the strip and another seam.
-/

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph Disc Depth Depth.Strip List

universe u
variable {V : Type u} {G H P : SimpleGraph V}
  {S T K D : Set V} {d n q m : ℕ} {A B C F : Set (List V)}
  {L M N X Y U O W Z I J I' J' W' : List V} {a b c r e f g h x y : V}

namespace Row

/-- Interior of the path through both seam ends. -/
abbrev rail (I : List V) (f : V) (X : List V) (g : V) (J : List V) :=
  I ++ f :: (X ++ g :: J)

theorem rail_long : 2 ≤ (rail I f X g J).length := by simp [rail]; omega

theorem rail_reverse :
    (rail I f X g J).reverse = rail J.reverse g X.reverse f I.reverse := by
  simp [rail]

variable [Finite V]

theorem bridge (left : Row G S a U b I f W.reverse e J)
    (strip : Row H T e W f X g W' h Y)
    (right : Row P K c O r J' h W'.reverse g I')
    (one : S ∩ T = nodes (Depth.segment e W f))
    (two : T ∩ K = nodes (Depth.segment g W' h))
    (sep : Disjoint S K) :
    Row (G ⊔ H ⊔ P) (S ∪ T ∪ K)
      a U b (rail I f X g I') c O r (rail J' h Y e J) := by
  have seam : S ∩ T = nodes (Depth.segment f W.reverse e) := by
    rw [← Strip.reverse,nodes_reverse,one]
  have mid : Row H T f X g W' h Y e W.reverse.reverse := by
    rw [List.reverse_reverse]
    exact strip.quarter
  have side : (S ∪ T) ∩ K = nodes (Depth.segment g W' h) := by
    rw [Set.union_inter_distrib_right,sep.inter_eq,Set.empty_union,two]
  have pq := left.quarter.join mid seam
  have all := pq.join right.back side
  simpa [rail] using all.back

/-- A twist exchanges the two seam ends of the second sector. -/
theorem twisted (left : Row G S a U b I f W.reverse e J)
    (strip : Row H T e W f X h W'.reverse g Y)
    (right : Row P K c O r J' h W'.reverse g I')
    (one : S ∩ T = nodes (Depth.segment e W f))
    (two : T ∩ K = nodes (Depth.segment g W' h))
    (sep : Disjoint S K) :
    Row (G ⊔ H ⊔ P) (S ∪ T ∪ K)
      a U b (rail I f X h J'.reverse) r O.reverse c (rail I'.reverse g Y e J) := by
  apply left.bridge strip right.reflect one _ sep
  rw [← Strip.reverse,nodes_reverse,two]

#print axioms rail
#print axioms rail_long
#print axioms rail_reverse
#print axioms bridge
#print axioms twisted

end Row
end GNRS.Tiles
