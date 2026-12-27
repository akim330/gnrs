import Proofs.Combinatorics.GNRSTilesOrders
import Proofs.Combinatorics.GNRSDepthOutcome

/-!
# Indexed split and twist on one active bare rim

The selected perimeter may be read in either direction and from
any starting corner. The new lists use exactly the indexing of
the corresponding cell replacement.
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

namespace Surface
open Assignment Surface.System

/-- A one-element family with its displayed order. -/
theorem single_order (nd : L.Nodup) (long : 3 ≤ L.length) :
    Perimeters (fun _ : Fin 1 => L) :=
  ⟨fun _ => nd,fun _ => long,fun _ _ _ _ _ => Subsingleton.elim _ _⟩

theorem active_nodes (ord : Same (p i) L) :
    exposed (p '' ({i} : Set (Fin q))) = exposed {L} := by
  rw [Set.image_singleton,exposed_one,exposed_one,ord.vertices]

theorem contained {A₀ B₀ C₀ : Set V} (sub : C₀ ⊆ T) :
    C₀ ∪ B₀ ⊆ (A₀ ∪ B₀) ∪ T :=
  Set.union_subset (sub.trans Set.subset_union_right)
    (Set.subset_union_right.trans Set.subset_union_left)

variable [Finite V]
  (s : Surface S (Set.range p) d) (o : Perimeters p)
  (ord : Same (p i) (four a U b M c O r N))
  (meet : S ∩ T = nodes (segment a U b) ∪ nodes (segment c O r))
  (off : ∀ x y, Rim (others p i) x y → x ∉ T)

include o ord meet off

theorem flat_indexed (w : Row G T a U b X c O r Y)
    (first : 0 < M.length + X.length) (second : 0 < N.length + Y.length) :
    Perimeters (revise {i} p (both (two b M c X.reverse) (two r N a Y.reverse))) ∧
    ∃ B : Surface (S ∪ T) (Set.range
        (revise {i} p (both (two b M c X.reverse) (two r N a Y.reverse)))) (d+1),
      ∀ x y, B.Edge x y ↔ s.Edge x y ∨ G.Adj x y := by
  obtain ⟨sep,A,eq⟩ := (s.atHole i ord).open_flat w (ord.simple (o.nd i)) meet off first second
  refine ⟨o.revised (Assignment.separate sep) off ?_,A.reindex (by rw [range_eq,range_two]; rfl),eq⟩
  rw [range_two,active_nodes ord,split_nodes,old_one]
  exact contained (flat_sub.trans w.inside)

theorem half_indexed (w : Row G T a U b X r O.reverse c Y) :
    Perimeters (revise {i} p (fun _ : Fin 1 => four b M c Y a N.reverse r X.reverse)) ∧
    ∃ B : Surface (S ∪ T) (Set.range
        (revise {i} p (fun _ : Fin 1 => four b M c Y a N.reverse r X.reverse))) (d+1),
      ∀ x y, B.Edge x y ↔ s.Edge x y ∨ G.Adj x y := by
  obtain ⟨nd,A,eq⟩ := (s.atHole i ord).open_half w (ord.simple (o.nd i)) meet off
  refine ⟨o.revised (single_order nd length_four) off ?_,A.reindex (by rw [range_eq,Assignment.range_one]; rfl),eq⟩
  rw [Assignment.range_one,active_nodes ord,twist_nodes,old_one]
  exact contained (twist_sub.trans w.inside)

#print axioms single_order
#print axioms active_nodes
#print axioms contained
#print axioms flat_indexed
#print axioms half_indexed

end Surface
end GNRS.Depth
