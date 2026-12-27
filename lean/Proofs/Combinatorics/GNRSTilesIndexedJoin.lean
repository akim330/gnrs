import Proofs.Combinatorics.GNRSTilesRead

/-!
# Indexed handle across the two current holes

The original passive indices stay exactly the same throughout
both cuts, even when the intermediate rims must be reordered.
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

/-- Read two selected indices of the original family as the two
active holes, without changing the drawing or its ordinary edges. -/
theorem initial_pair (s : Surface S (Set.range p) d) (o : Perimeters p) (ne : i ≠ j) :
    Perimeters (revise {i,j} p (both (p i) (p j))) ∧
    ∃ s' : Surface S (Set.range (revise {i,j} p (both (p i) (p j)))) d,
      ∀ x y, s'.Edge x y ↔ s.Edge x y := by
  have eq : Set.range (both (p i) (p j)) = p '' ({i,j} : Set (Fin q)) := by
    rw [range_two,Set.image_insert_eq,Set.image_singleton]
  refine ⟨o.install (Assignment.separate (o.distinct ne)) (by rw [eq]; exact o.outside _),?_⟩
  have setEq : Set.range p = Set.range (revise {i,j} p (both (p i) (p j))) := by
    rw [range_eq,eq,← Set.image_union,Set.union_compl_self,Set.image_univ]
  exact ⟨s.reindex setEq,fun _ _ => Iff.rfl⟩

variable [Finite V]

theorem join_indexed (s : Surface S (Set.range (revise J₀ p (both L Z))) d)
    (o : Perimeters p) (legs : Perimeters (revise J₀ p (both L Z)))
    (left : Same L (two a U b M)) (right : Same Z (two c O r N))
    (meet : S ∩ T = nodes (segment a U b) ∪ nodes (segment c O r))
    (off : ∀ x y, Rim (p '' J₀ᶜ) x y → x ∉ T)
    (w : Row G T a U b X c O r Y) :
    Perimeters (revise J₀ p (fun _ : Fin 1 => four b M a Y.reverse r N c X.reverse)) ∧
    ∃ B : Surface (S ∪ T) (Set.range
        (revise J₀ p (fun _ : Fin 1 => four b M a Y.reverse r N c X.reverse))) (d+1),
      ∀ x y, B.Edge x y ↔ s.Edge x y ∨ G.Adj x y := by
  have sep := left.separate right legs.chosen.read_pair
  have eq : Set.range (revise J₀ p (both L Z)) = {L,Z} ∪ p '' J₀ᶜ := by
    rw [range_eq,range_two]
  obtain ⟨nd,D',vis⟩ := ((s.reindex eq).reorder (left.two right _)).open_join w sep meet off
  refine ⟨o.install (single_order nd length_four) ?_,D'.updated (Assignment.range_one _),vis⟩
  have clear := legs.passive
  rw [range_two,exposed_two,left.vertices,right.vertices,← exposed_two,old_two] at clear
  rw [Assignment.range_one,join_nodes]
  exact (Set.disjoint_union_right.mpr ⟨clear,o.clear off⟩).mono_right
    (contained (flat_sub.trans w.inside))

#print axioms initial_pair
#print axioms join_indexed
end Surface
end GNRS.Depth
