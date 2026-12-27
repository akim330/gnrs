import Proofs.Combinatorics.GNRSTilesInherit

/-!
# Boundary lists on the two sides of a vertical cut

The upper bank is listed left to right and the lower bank right
to left. In the left piece the new bar is traversed downwards.
In the right piece it is traversed upwards.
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

/-- Interior positions of a pair of pins on opposite banks. -/
structure Location (d : Corners V) (x y : V) where
  UL : List V
  UR : List V
  OL : List V
  OR : List V
  upper : d.U = UL ++ x :: UR
  lower : d.O = OR ++ y :: OL

namespace Location
variable (Z : Location d x y)

def leftArc := Z.OL ++ d.r :: (d.N ++ d.a :: Z.UL)
def rightArc := Z.UR ++ d.b :: (d.W ++ d.c :: Z.OR)

def left (M : List V) : Corners V := ⟨d.a,Z.UL,x,M,y,Z.OL,d.r,d.N⟩
def right (M : List V) : Corners V := ⟨x,Z.UR,d.b,d.W,d.c,Z.OR,y,M.reverse⟩

theorem rotation : d.rim ~r (x :: (Z.rightArc ++ y :: Z.leftArc)) := by
  simpa [Corners.rim,Depth.Strip.four,Z.upper,Z.lower,leftArc,rightArc] using
    (List.isRotated_append (l := d.a :: Z.UL)
      (l' := x :: (Z.UR ++ d.b :: (d.W ++ d.c :: (Z.OR ++ y :: (Z.OL ++ d.r :: d.N))))))

theorem left_order : Depth.segment x M y ++ Z.leftArc ~r (Z.left M).rim := by
  simpa [Corners.rim,Depth.Strip.four,Depth.segment,left,leftArc] using
    (List.isRotated_append (l := x :: (M ++ y :: (Z.OL ++ d.r :: d.N))) (l' := d.a :: Z.UL))

theorem right_order : (Depth.segment x M y).reverse ++ Z.rightArc ~r (Z.right M).rim := by
  simpa [Corners.rim,Depth.Strip.four,Depth.segment,right,rightArc] using
    (List.isRotated_append (l := y :: M.reverse)
      (l' := x :: (Z.UR ++ d.b :: (d.W ++ d.c :: Z.OR))))

theorem left_nodes :
    nodes (Z.left M).rim = nodes (Depth.segment x M y) ∪ nodes Z.leftArc := by
  rw [← rotated_nodes Z.left_order,nodes_append]

theorem right_nodes :
    nodes (Z.right M).rim = nodes (Depth.segment x M y) ∪ nodes Z.rightArc := by
  rw [← rotated_nodes Z.right_order,nodes_append,nodes_reverse]

theorem left_sub : nodes (Z.left M).rim ⊆ nodes d.rim ∪ nodes (Depth.segment x M y) := by
  rw [Z.left_nodes,rotated_nodes Z.rotation]
  rintro t (h|h)
  · exact .inr h
  exact .inl (List.mem_cons_of_mem _ (mem_append_right _ (List.mem_cons_of_mem _ h)))

theorem right_sub : nodes (Z.right M).rim ⊆ nodes d.rim ∪ nodes (Depth.segment x M y) := by
  rw [Z.right_nodes,rotated_nodes Z.rotation]
  rintro t (h|h)
  · exact .inr h
  exact .inl (List.mem_cons_of_mem _ (mem_append_left _ h))

theorem left_flank : nodes (Depth.segment d.r d.N d.a) ⊆ nodes Z.leftArc := by
  intro t h
  simp only [Depth.segment,mem_nodes,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at h
  simp only [leftArc,mem_nodes,List.mem_cons,List.mem_append]
  tauto

theorem right_flank : nodes (Depth.segment d.b d.W d.c) ⊆ nodes Z.rightArc := by
  intro t h
  simp only [Depth.segment,mem_nodes,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at h
  simp only [rightArc,mem_nodes,List.mem_cons,List.mem_append]
  tauto

#print axioms Location
#print axioms leftArc
#print axioms rightArc
#print axioms left
#print axioms right
#print axioms rotation
#print axioms left_order
#print axioms right_order
#print axioms left_nodes
#print axioms right_nodes
#print axioms left_sub
#print axioms right_sub
#print axioms left_flank
#print axioms right_flank

end Location
end GNRS.Tiles
