import Proofs.Combinatorics.GNRSChannelRingBars
import Proofs.Combinatorics.GNRSChannelRingGuarded

/-!
# Orienting a tile for a traversal of the entire ring

A sector or strip may be traversed in either horizontal direction.
Reflection keeps the lower and upper sides in place, reverses
their lists, and exchanges the two vertical seams. The adjacency
graph of the tile is unchanged.
-/

namespace GNRS.Tiles
open SimpleGraph Set Disc List Depth.Strip

variable {V : Type*} {G : SimpleGraph V}
  {a b c d : V} {X W Y L : List V} {q : ℕ} {x y : ℕ → V} {S : Set V}

/-- One patch traversed from the left seam to the right seam,
with positive-index paths missing the horizontal sides. -/
structure Traversal (G : SimpleGraph V) (S : Set V)
    (a : V) (X : List V) (b : V) (W : List V)
    (c : V) (Y : List V) (d : V) (L : List V)
    (q : ℕ) (x y : ℕ → V) where
  patch : ∃ F, Disc.Patch G S (four a X b W c Y d L) F
  rails : Rails (tile G S (four a X b W c Y d L)) S
    (nodes (Depth.segment d L a)) (nodes (Depth.segment b W c)) q x y
  clear : ∀ i, 0 < i → i ≤ q → Disjoint (nodes (rails.path i)) (shores a X b c Y d)

namespace Traversal

theorem reflect : Depth.Surface.Same (four a X b W c Y d L)
    (four b X.reverse a L.reverse d Y.reverse c W.reverse) := by
  refine Row.backwards.trans (.inl ?_)
  simpa [four] using (List.isRotated_append
    (l := a :: (L.reverse ++ d :: (Y.reverse ++ c :: W.reverse))) (l' := b :: X.reverse))

theorem reflect_shores :
    shores b X.reverse a d Y.reverse c = shores a X b c Y d := by
  rw [shores,shores,← Depth.Strip.reverse,← Depth.Strip.reverse,nodes_reverse,nodes_reverse]

variable (P : Traversal G S a X b W c Y d L q x y)

abbrev Tight := P.rails.TightL ∧ P.rails.TightR

/-- Reverse the paths and return the chosen incidence properties. -/
theorem flip :
    ∃ Q : Traversal G S b X.reverse a L.reverse d Y.reverse c W.reverse q y x,
      (P.Tight → Q.Tight) ∧ ∀ i, Q.rails.path i = (P.rails.path i).reverse := by
  obtain ⟨_,f⟩ := P.patch
  have left : nodes (Depth.segment b W c) = nodes (Depth.segment c W.reverse b) := by
    rw [← Depth.Strip.reverse,nodes_reverse]
  have right : nodes (Depth.segment d L a) = nodes (Depth.segment a L.reverse d) := by
    rw [← Depth.Strip.reverse,nodes_reverse]
  have eq : tile G S (four a X b W c Y d L) =
      tile G S (four b X.reverse a L.reverse d Y.reverse c W.reverse) :=
    tile_same G S reflect
  let B := P.rails.flip.adapt eq.le left right (x' := y) (y' := x)
    (fun _ _ => rfl) (fun _ _ => rfl)
  have clear (i) (p : 0 < i) (t : i ≤ q) :
      Disjoint (nodes (B.path i)) (shores b X.reverse a d Y.reverse c) := by
    change Disjoint (nodes (P.rails.path i).reverse) _
    rw [nodes_reverse,reflect_shores]
    exact P.clear i p t
  refine ⟨⟨f.reorder reflect,B,clear⟩,?_,fun _ => rfl⟩
  rintro ⟨l,r⟩
  obtain ⟨h,k⟩ := P.rails.tight_flip l r
  exact ⟨Rails.adapt_left h eq.le left right (fun _ _ => rfl) (fun _ _ => rfl),
    Rails.adapt_right k eq.le left right (fun _ _ => rfl) (fun _ _ => rfl)⟩

/-- Use the inherited pin labels at the selected indices only. -/
theorem endpoints {x' y' : ℕ → V}
    (src : ∀ i ≤ q, x i = x' i) (dst : ∀ i ≤ q, y i = y' i) :
    ∃ Q : Traversal G S a X b W c Y d L q x' y',
      (P.Tight → Q.Tight) ∧ Q.rails.path = P.rails.path := by
  exact ⟨⟨P.patch,P.rails.adapt le_rfl rfl rfl src dst,P.clear⟩,
    fun h => ⟨Rails.adapt_left h.1 le_rfl rfl rfl src dst,
      Rails.adapt_right h.2 le_rfl rfl rfl src dst⟩,rfl⟩

#print axioms reflect
#print axioms reflect_shores
#print axioms flip
#print axioms endpoints
end Traversal

end GNRS.Tiles
