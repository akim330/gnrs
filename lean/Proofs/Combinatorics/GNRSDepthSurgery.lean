import Proofs.Combinatorics.GNRSDepthStripOrders

/-!
# Genus and perimeter changes under strip surgery

The surface parameter is Euler genus plus number of holes. It
increases by one in all three operations. Splitting one hole
therefore leaves genus unchanged, inserting a half twist adds
one to the genus, and joining two holes adds two. Every new
perimeter is proved simple from the intersection hypothesis.

All old ordinary edges remain at their labels. The added patch
contributes all its polygon sides, including the original graph
edges that it covers.
-/

noncomputable section
open scoped Classical
namespace GNRS.Depth
open SimpleGraph Vortex

universe u
variable {V : Type u}

open Disc List
variable {L M N A B C D U O : List V} {x y a b c r : V}

variable {P Q X Y : List V} {R R' H F : Set (List V)} {S T : Set V}
  {G : SimpleGraph V} {d : ℕ}

namespace Surface
open Strip
variable [Finite V]

/-- An untwisted strip in one hole. Both remaining cycles must
have at least three vertices. Either contributing path can be
a single edge if the other has nonempty interior. -/
theorem split_strip (B : Surface S (insert (four a U b M c O r N) H) d)
    (D : Disc.Patch G T (four a U b X c O r Y) F)
    (nd : (four a U b M c O r N).Nodup)
    (meet : S ∩ T = nodes (segment a U b) ∪ nodes (segment c O r))
    (other : ∀ x y, Rim H x y → x ∉ T)
    (first : 0 < M.length + X.length) (second : 0 < N.length + Y.length) :
    Separate (two b M c X.reverse) (two r N a Y.reverse) ∧
    ∃ C : Surface (S ∪ T) (insert (two b M c X.reverse) (insert (two r N a Y.reverse) H)) (d+1),
      ∀ x y, C.Edge x y ↔ B.Edge x y ∨ Side (polygons F) x y := by
  have sub := Strip.listed B (Set.mem_insert _ _) ((show 2 ≤ 3 by decide).trans length_four)
  have m := split_simple nd D.nd sub D.inside meet first second
  exact ⟨m,(split_order nd D.nd m).attach_at B D (Banks.mk_four nd) meet other
    (by simp) (by rw [Set.insert_union,Set.singleton_union])⟩

/-- A twisted strip in one hole. The second sewing path is
traversed backwards on the incoming disk. -/
theorem crosscap (B : Surface S (insert (four a U b M c O r N) H) d)
    (D : Disc.Patch G T (four a U b X r O.reverse c Y) F)
    (nd : (four a U b M c O r N).Nodup)
    (meet : S ∩ T = nodes (segment a U b) ∪ nodes (segment c O r))
    (other : ∀ x y, Rim H x y → x ∉ T) :
    (four b M c Y a N.reverse r X.reverse).Nodup ∧
    ∃ C : Surface (S ∪ T) (insert (four b M c Y a N.reverse r X.reverse) H) (d+1),
      ∀ x y, C.Edge x y ↔ B.Edge x y ∨ Side (polygons F) x y := by
  have sub := Strip.listed B (Set.mem_insert _ _) ((show 2 ≤ 3 by decide).trans length_four)
  have m := twist_simple nd D.nd sub D.inside meet
  exact ⟨m,(twist_order nd D.nd m).attach_at B D (Banks.mk_four nd) meet other
    (by simp) (by simp)⟩

/-- Add a handle by joining two distinct holes. Each hole
contributes one of the two sewing paths. -/
theorem handle (B : Surface S (insert (two a U b M) (insert (two c O r N) H)) d)
    (D : Disc.Patch G T (four a U b X c O r Y) F)
    (sep : Separate (two a U b M) (two c O r N))
    (meet : S ∩ T = nodes (segment a U b) ∪ nodes (segment c O r))
    (other : ∀ x y, Rim H x y → x ∉ T) :
    (four b M a Y.reverse r N c X.reverse).Nodup ∧
    ∃ C : Surface (S ∪ T) (insert (four b M a Y.reverse r N c X.reverse) H) (d+1),
      ∀ x y, C.Edge x y ↔ B.Edge x y ∨ Side (polygons F) x y := by
  have left := Strip.listed B (Set.mem_insert _ _) ((show 2 ≤ 3 by decide).trans sep.long)
  have right := Strip.listed B (.inr (Set.mem_insert _ _)) ((show 2 ≤ 3 by decide).trans sep.tall)
  have m := join_simple sep D.nd left right D.inside meet
  exact ⟨m,(join_order sep D.nd m).attach_at B D (Banks.mk_four D.nd) meet other
    (by rw [Set.insert_union,Set.singleton_union]) (by simp)⟩

#print axioms split_strip
#print axioms crosscap
#print axioms handle

end Surface
end GNRS.Depth
