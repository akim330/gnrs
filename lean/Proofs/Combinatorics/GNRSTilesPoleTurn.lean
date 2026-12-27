import Proofs.Combinatorics.GNRSTilesPoleSplit
import Proofs.Combinatorics.GNRSRoundSheet

/-!
# Constructing the rotated rim

In the old order cut at the pole, the comparison of the previous
and next rim neighbors is the orientation of the pole. It is
constant because all spokes end at the same pole. The move puts the
rim incidences first, with the opposite comparison. Every other
edge at the rim now has a single prescribed orientation.
-/

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph Disc Column Column.Spin Depth

universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {L M : List V}
  {x y z a b : V} {S T : Set V} {c d : V → V → ℤ}

namespace Pole

variable {D : Rotation (cone G L)}

/-- Replace the pole's position by the reversed block of rim neighbors. -/
def First.rotation (h : First D) : Rotation G where
  rank x := move (rank D x) (row L x)
  inj x := by
    intro y hy z hz e
    have eq : some y = some z := D.inj (some x) hy hz (injective (rank D x) (row L x) e)
    exact Option.some.inj eq
  flat c d u v := by
    simp_rw [fun x => local_pair (rank D x) (row L x) (c x) (d x) (u.balance x) (v.balance x)]
    rw [Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (h.equal u v)

omit [Fintype V] in
theorem circuit (a : Round.Circuit G L) :
    Round.Circuit (cone G L) (L.map some) := by
  refine ⟨a.nd.map (Option.some_injective _),by simpa using a.long,?_⟩
  intro x y e
  obtain ⟨x,y,h,rfl,rfl⟩ := e.of_map
  exact a.edge h

variable (h : First D) (a₀ : Round.Circuit G L)
  (I : Round.Indexing D (L.map some))

include h a₀ I

theorem First.old (p : Next L a x) (s : Next L x b) :
    sign (rank D x a) (rank D x b) = I.height none := by
  have adj : (cone G L).Adj (some x) none := p.right
  have k := I.contact adj (by simp)
  rw [I.at_vertex (p.map some) (s.map some),Round.side,
    sign_gt (h x s.left b (a₀.edge s)),sign_gt (h x s.left a (a₀.edge p).symm),
    sub_self,add_zero] at k
  exact k.symm

theorem First.unit : I.height none = 1 ∨ I.height none = -1 := by
  obtain ⟨x,m⟩ := Disc.inhabited a₀.connected
  obtain ⟨a,b,p,s⟩ := a₀.adjacent m
  rw [← h.old a₀ I p s]
  have ne : rank D x a ≠ rank D x b := by
    intro e
    have eq : some a = some b := D.inj (some x) (a₀.edge p).symm (a₀.edge s) e
    exact p.asymm a₀.nd a₀.long ((Option.some.inj eq).symm ▸ s)
  exact ne.lt_or_gt.imp sign_lt sign_gt

theorem First.turn (p : Next L a x) (s : Next L x b) (off : ¬Border L x y) :
    Round.side (h.rotation.rank x a) (h.rotation.rank x b) (h.rotation.rank x y) =
      -I.height none := by
  have l : a ∈ row L x := Or.inr p
  have r : b ∈ row L x := Or.inl s
  have t : y ∉ row L x := off
  simp only [rotation,Round.side,backwards _ _ l r,h.old a₀ I p s,
    sign_lt (earlier _ _ l t),sign_lt (earlier _ _ r t),sub_self,add_zero]

#print axioms First.rotation
#print axioms circuit
#print axioms First.old
#print axioms First.unit
#print axioms First.turn

end Pole
end GNRS.Tiles
