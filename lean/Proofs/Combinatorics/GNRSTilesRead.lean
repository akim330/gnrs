import Proofs.Combinatorics.GNRSTilesIndexed

/-!
# Reading the two holes left by the first cut

The indexing equivalence recovers both the orders on the newly
installed holes and their disjointness from all passive rims.
-/

noncomputable section
open scoped Classical
namespace GNRS.Depth
open SimpleGraph Disc GNRS.Tiles Strip List

universe u
variable {V : Type u} {G H P : SimpleGraph V}
  {S T K D : Set V} {d n q m : ℕ} {A B C F : Set (List V)}
  {L M N X Y U O W Z I J I' J' W' : List V} {a b c r e f g h x y : V}

variable {p : Fin q → List V} {u v : Fin n → List V} {J₀ : Set (Fin q)}
  {i j : Fin q}

open Surface Surface.System Surface.Assignment

namespace Perimeters

theorem distinct (o : Perimeters p) (ne : i ≠ j) : Separate (p i) (p j) :=
  ⟨o.nd i,o.nd j,o.long i,o.long j,
    Set.disjoint_left.mpr (fun _ a b => ne (o.unique a b))⟩

variable (o : Perimeters (revise J₀ p u))
include o

theorem chosen : Perimeters u := by
  constructor
  · intro k
    simpa only [add] using o.nd (index J₀ n (.inr k))
  · intro k
    simpa only [add] using o.long (index J₀ n (.inr k))
  intro k l x h g
  apply Sum.inr.inj (α := ↥J₀ᶜ)
  apply (index J₀ n).injective
  exact o.unique (x := x) (by rwa [add]) (by rwa [add])

theorem passive : Disjoint (exposed (p '' J₀ᶜ)) (exposed (Set.range u)) := by
  apply Set.disjoint_left.mpr
  rintro x ⟨_,⟨i,m,rfl⟩,h⟩ ⟨_,⟨j,rfl⟩,g⟩
  have ne : (Sum.inl (⟨i,m⟩ : ↥J₀ᶜ) : ↥J₀ᶜ ⊕ Fin n) ≠ .inr j := by simp
  apply ne
  apply (index J₀ n).injective
  exact o.unique (x := x) (by rwa [old]) (by rwa [add])

omit o

theorem read_pair (o : Perimeters (both L Z)) : Separate L Z :=
  o.distinct (i := 0) (j := 1) (by decide)

#print axioms distinct
#print axioms chosen
#print axioms passive
#print axioms read_pair
end Perimeters
end GNRS.Depth
