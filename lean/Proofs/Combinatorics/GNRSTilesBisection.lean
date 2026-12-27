import Proofs.Combinatorics.GNRSTilesHalves

/-!
# One cut preserving the two resulting ladders

No induced edge of the original disk escapes the two halves.
Each flank lies on only its designated side. The two new perimeters
traverse the cut in opposite orders, suitable for oriented gluing.
-/

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph List Disc Set
open GNRS.Strip (Corners)

universe u
variable {V : Type u} {G H : SimpleGraph V}
  {L M N W U O X Y P Q U₀ U₁ U₂ O₀ O₁ O₂ : List V} {a b c x y z w : V}
  {S T A B C D K F : Set V} {d : Corners V}
  {l r i j t : ℕ} {pin : Bool → ℕ → V} {bar : ℕ → Set V}

/-- A bisection at the two pins of bar i. -/
structure Bisection (G : SimpleGraph V) (S : Set V) (d : Corners V)
    (l r i : ℕ) (pin : Bool → ℕ → V) (bar : ℕ → Set V) where
  site : Location d (pin true i) (pin false i)
  M : List V
  A : Set V
  B : Set V
  left : Ladder G A (site.left M) l i pin bar
  right : Ladder G B (site.right M) i r pin bar
  split : SplitAt G S A B (nodes (Depth.segment (pin true i) M (pin false i)))
  line : Line G (pin true i) (pin false i) (Depth.segment (pin true i) M (pin false i))
  fresh : Disjoint (nodes M) (nodes d.rim)
  before : Disjoint (nodes site.leftArc) B
  after : Disjoint (nodes site.rightArc) A
  intact : ∀ t, l < t → t < r → t ≠ i →
    Disjoint (nodes (Depth.segment (pin true i) M (pin false i))) (bar t)

theorem cut_inside (s : Slice G S x y W O (Depth.segment x M y)) :
    Disjoint (nodes M) (nodes (x :: (W ++ y :: O))) := by
  apply Set.disjoint_left.mpr
  intro v h m
  have out := (s.path (List.mem_cons_of_mem _ (mem_append_left _ h))).2
  have nd := List.nodup_cons.mp s.chord.nd
  simp only [mem_nodes,List.mem_cons,List.mem_append] at m
  rcases m with rfl|a|rfl|a
  · exact nd.1 (mem_append_left _ h)
  · exact out (.inl a)
  · exact nd.2.disjoint h mem_cons_self
  exact out (.inr a)

theorem Ladder.bisect [Finite V] (R : Ladder G S d l r pin bar) (li : l < i) (ir : i < r) :
    Nonempty (Bisection G S d l r i pin bar) := by
  obtain ⟨Z⟩ := R.location li ir
  obtain ⟨M,s,off⟩ := R.protected_cut li ir Z.rotation
    (by simp [Location.rightArc]) (by simp [Location.leftArc])
  have split := SplitAt.of_slice s
  have left := R.before ir Z split (s.right_frame.rotate Z.left_order) off
  have f := s.flip.right_frame.rotate (Z.right_order (M := M))
  rw [nodes_reverse] at f
  have right := R.after li Z split f off
  refine ⟨Z,M,_,_,left,right,split,s.chord.toLine,?_,?_,GNRS.Strip.drop_old s,off⟩
  · rw [rotated_nodes Z.rotation]
    exact cut_inside s
  simpa only [GNRS.Strip.retain,nodes_reverse] using GNRS.Strip.drop_old s.flip

#print axioms Bisection
#print axioms cut_inside
#print axioms Ladder.bisect

end GNRS.Tiles
