import Proofs.Combinatorics.GNRSRouteGuide

/-!
# A rerouting theorem with explicit layers and private paths

Use the first d spokes for the layer test. Keep all the remaining
gates available for the rerouted matching.
-/

noncomputable section
open scoped Classical
namespace GNRS.Route
open SimpleGraph Disc Bend Set

variable {V : Type*} {m n d k : ℕ} {G H : SimpleGraph V} {I J A B C S : Set V}
  {f : Fin n → V} {g : Fin m → V} {i j : Fin m} {x y z : V}

/-- The initial portions of all m spokes meet all the layers
and link up with the prescribed entrance edges of u. -/
structure Screen (u : Guide G I J f g) (A : Fin m → Set V) (W : Fin d → Set V) : Prop where
  room : d ≤ m
  intended : ∀ i, A i ⊆ J \ I
  path : ∀ i, (G.induce (A i)).Connected
  separate : ∀ i j, i ≠ j → Disjoint (A i) (A j)
  start : ∀ i, u.step i ∈ A i
  inside : ∀ r, W r ⊆ J \ I
  conn : ∀ r, (G.induce (W r)).Connected
  apart : ∀ r s, r ≠ s → Disjoint (W r) (W s)
  cross : ∀ r i, (W r ∩ A i).Nonempty
  shield : ∀ r C, (G.induce C).Connected → (C ∩ I).Nonempty → Disjoint (W r) C → C ⊆ J

namespace Screen
variable {u : Guide G I J f g} {P : Fin m → Set V} {W : Fin d → Set V}
  (s : Screen u P W)

def layers : Layers u.graph (Set.range f) d where
  layer := W
  spoke i := u.track (i.castLE s.room) ∪ P (i.castLE s.room)
  layers r := u.inner (s.inside r) (s.conn r)
  spokes _ := u.spoke (s.intended _) (s.path _) (s.start _)
  separate := s.apart
  different := by
    intro i j ne
    have h : i.castLE s.room ≠ j.castLE s.room := fun e => ne (Fin.ext (congrArg (fun a : Fin m => a.val) e))
    exact u.separate (s.intended _) (s.intended _) h (s.separate _ _ h)
  starts i := ⟨_,.inl (u.foot (i.castLE s.room)),mem_range_self _⟩
  meet r i := (s.cross r (i.castLE s.room)).mono (inter_subset_inter_right _ subset_union_right)

include s in
theorem rooted [Finite V] [NeZero m] (b : Band G u.graph I f)
    (big : 4 ≤ k) (size : 2*k+2 ≤ d) (h : Ear.Crooked G S f k) :
    Ear.Crooked G (J ∪ Set.range g) g k :=
  Route.rooted b u.gates s.layers s.shield big size h


#print axioms layers
#print axioms rooted

end Screen
#print axioms Screen
end GNRS.Route
