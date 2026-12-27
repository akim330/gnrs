import Proofs.Combinatorics.GNRSClosingExit
import Proofs.Combinatorics.GNRSClosingCross

/-!
# The closing stage

If no vertex was deleted, both cells contain a cross and nothing more
has to be done. Otherwise the crossover through a deleted vertex is
used. The number of further deletions is at most 2 * max k 1 and does
not depend on the earlier deletions.
-/

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph Disc Column Depth Depth.Surface Round Flat Steiner Bend Strip

universe u

/-- Patterns do not depend on how the exceptional set is written. -/
theorem Active.regard_free {V : Type u} [Fintype V] {E : SimpleGraph V} {T Z Z' : Set V}
    {M : List V} {n d s : ℕ} {Q : Family n → Prop} (a : Active E T Z M n d) (eq : Z = Z') :
    (a.regard eq).Free s Q ↔ a.Free s Q := by
  subst eq
  exact Iff.rfl

/-- S7. -/
theorem closing (t ℓ k s : ℕ) : Closing.{u} t ℓ k s := by
  intro n' d'
  refine ⟨max n' (max k 1 + 6),max k 1 + 4 + max d' 2 + (s+9),2 * max k 1,?_⟩
  intro V _ G H S Z W K q m f cell net A i n d c e w N M a D h g tw X st small v
  by_cases none : W ∪ X = ∅
  · have ed : e ≤ d := by have := st.spare; omega
    have he : 1 ≤ e := by have := (v.place 0).room; omega
    have cross := v.crosses (s' := s) st none (by omega) (by omega) (by omega)
    exact ⟨v.rooms.next st.base (small.trans (Nat.le_add_right _ _)) (le_max_left _ _)
        (by omega),_,_,_,_,e,D,g,tw.v,_,_,tw.arm,st.spare,st.cuts,st.second,
      v.rooms.parted st.base he ed (small.trans (Nat.le_add_right _ _)) (le_max_left _ _)
        (by omega) (by omega),
      .inl ⟨fun free => cross 0 (((v.act 0).regard_free (Set.union_assoc Z W X)).mp free),
        fun free => cross 1 (((v.act 1).regard_free (Set.union_assoc Z W X)).mp free)⟩⟩
  exact closing_exit v none st small (by omega) (by omega)

#print axioms Active.regard_free
#print axioms closing
end GNRS.Tiles
