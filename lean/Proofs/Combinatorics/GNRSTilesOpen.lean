import Proofs.Combinatorics.GNRSTilesBridge

/-!
# Surgery with a composite disk on a bare surface

The exchange of banks depends only on the boundary orders.
The incoming disk may have interior subdivisions left over
from either rectangular sector or from an earlier strip.
-/

noncomputable section
open scoped Classical
namespace GNRS.Depth
open SimpleGraph Disc GNRS.Tiles Strip List

universe u
variable {V : Type u} {G H P : SimpleGraph V}
  {S T K D : Set V} {d n q m : ℕ} {A B C F : Set (List V)}
  {L M N X Y U O W Z I J I' J' W' : List V} {a b c r e f g h x y : V}

namespace Surface
variable [Finite V]

/-- Flat strip on one perimeter. -/
theorem open_flat (s : Surface S ({four a U b M c O r N} ∪ F) d)
    (w : Row G T a U b X c O r Y) (nd : (four a U b M c O r N).Nodup)
    (meet : S ∩ T = nodes (segment a U b) ∪ nodes (segment c O r))
    (off : ∀ x y, Rim F x y → x ∉ T)
    (first : 0 < M.length + X.length) (second : 0 < N.length + Y.length) :
    Separate (two b M c X.reverse) (two r N a Y.reverse) ∧
    ∃ s' : Surface (S ∪ T) ({two b M c X.reverse,two r N a Y.reverse} ∪ F) (d+1),
      ∀ x y, s'.Edge x y ↔ s.Edge x y ∨ G.Adj x y := by
  have sub := Strip.listed s (.inl (Set.mem_singleton _))
    ((show 2 ≤ 3 by decide).trans length_four)
  have sep := split_simple nd w.nd sub w.inside meet first second
  exact ⟨sep,sew_disk s w ((split_order nd w.nd sep).sew (Banks.mk_four nd)
    meet off w.inside) rfl⟩

/-- A half twist on one perimeter. -/
theorem open_half (s : Surface S ({four a U b M c O r N} ∪ F) d)
    (w : Row G T a U b X r O.reverse c Y) (nd : (four a U b M c O r N).Nodup)
    (meet : S ∩ T = nodes (segment a U b) ∪ nodes (segment c O r))
    (off : ∀ x y, Rim F x y → x ∉ T) :
    (four b M c Y a N.reverse r X.reverse).Nodup ∧
    ∃ s' : Surface (S ∪ T) ({four b M c Y a N.reverse r X.reverse} ∪ F) (d+1),
      ∀ x y, s'.Edge x y ↔ s.Edge x y ∨ G.Adj x y := by
  have sub := Strip.listed s (.inl (Set.mem_singleton _))
    ((show 2 ≤ 3 by decide).trans length_four)
  have ok := twist_simple nd w.nd sub w.inside meet
  exact ⟨ok,sew_disk s w ((twist_order nd w.nd ok).sew (Banks.mk_four nd)
    meet off w.inside) rfl⟩

/-- A strip joining distinct perimeters. -/
theorem open_join (s : Surface S ({two a U b M,two c O r N} ∪ F) d)
    (w : Row G T a U b X c O r Y) (sep : Separate (two a U b M) (two c O r N))
    (meet : S ∩ T = nodes (segment a U b) ∪ nodes (segment c O r))
    (off : ∀ x y, Rim F x y → x ∉ T) :
    (four b M a Y.reverse r N c X.reverse).Nodup ∧
    ∃ s' : Surface (S ∪ T) ({four b M a Y.reverse r N c X.reverse} ∪ F) (d+1),
      ∀ x y, s'.Edge x y ↔ s.Edge x y ∨ G.Adj x y := by
  have left := Strip.listed s (.inl (Set.mem_insert _ _)) ((show 2 ≤ 3 by decide).trans sep.long)
  have right := Strip.listed s (.inl (.inr (Set.mem_singleton _)))
    ((show 2 ≤ 3 by decide).trans sep.tall)
  have ok := join_simple sep w.nd left right w.inside meet
  exact ⟨ok,sew_disk s w ((join_order sep w.nd ok).sew (Banks.mk_four w.nd)
    meet off w.inside) rfl⟩

#print axioms open_flat
#print axioms open_half
#print axioms open_join

end Surface
end GNRS.Depth
