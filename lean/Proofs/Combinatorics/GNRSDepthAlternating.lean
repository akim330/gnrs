import Proofs.Combinatorics.GNRSDepthStrands

/-!
# Two complementary edge families on the active holes

Only the separation of these families is needed to compute
the exposed sides after attaching a strip. The order of the two
paths in a family and their individual orientations do not matter.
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

namespace Strip
variable {E J K : V → V → Prop}

/-- Undirected edges belonging to either of two boundary paths. -/
def pair (A C : List V) (x y : V) := Along A x y ∨ Along C x y

theorem swap_pair : pair A C = pair C A := by
  funext x y
  exact propext or_comm

theorem reverse_left : pair (segment b U.reverse a) C = pair (segment a U b) C := by
  funext x y
  exact propext (or_congr line_reverse Iff.rfl)

theorem reverse_right : pair C (segment b U.reverse a) = pair C (segment a U b) := by
  funext x y
  exact propext (or_congr Iff.rfl line_reverse)

/-- The two edge families partition the active perimeter edges. -/
structure Alternates (R : Set (List V)) (E J : V → V → Prop) : Prop where
  sides : ∀ x y, Rim R x y ↔ E x y ∨ J x y
  apart : ∀ ⦃x y⦄, E x y → J x y → False

theorem Alternates.flip (h : Alternates R E J) : Alternates R J E :=
  ⟨fun x y => (h.sides x y).trans or_comm,fun _ _ e m => h.apart m e⟩

theorem separate (nd : L.Nodup) (len : 3 ≤ L.length)
    (steps : ∀ x y, Next L x y ↔ E x y ∨ J x y)
    (src : ∀ ⦃x y z⦄, E x y → J x z → False) :
    Alternates {L} (fun x y => E x y ∨ E y x) (fun x y => J x y ∨ J y x) := by
  constructor
  · intro x y
    rw [rim_one,Border,steps,steps]
    tauto
  rintro x y (a|a) (b|b)
  · exact src a b
  · exact ((steps x y).mpr (.inl a)).asymm nd len ((steps y x).mpr (.inr b))
  · exact ((steps y x).mpr (.inl a)).asymm nd len ((steps x y).mpr (.inr b))
  exact src a b

theorem cycle (nd : (two a U b M).Nodup) (len : 3 ≤ (two a U b M).length) :
    Alternates {two a U b M} (Along (segment a U b)) (Along (segment b M a)) := by
  refine separate nd len (fun _ _ => two_steps nd) ?_
  intro x y z g h
  exact (List.nodup_append'.mp (show ((a :: U) ++ (b :: M)).Nodup from nd)).2.2
    (start (L := a :: U) g) (start (L := b :: M) h)

theorem positions (nd : (four a U b M c O r N).Nodup) :
    Disjoint (nodes (a :: U) ∪ nodes (c :: O)) (nodes (b :: M) ∪ nodes (r :: N)) := by
  have left : ((a :: U) ++ ((b :: M) ++ ((c :: O) ++ (r :: N)))).Nodup := by
    simpa [four] using nd
  obtain ⟨_,k,h⟩ := List.nodup_append'.mp left
  obtain ⟨_,q,u⟩ := List.nodup_append'.mp k
  have m := (List.nodup_append'.mp q).2.2
  rw [Set.disjoint_left]
  rintro x (l|l) (v|v)
  · exact h l (List.mem_append_left _ v)
  · exact h l (List.mem_append_right _ (List.mem_append_right _ v))
  · exact u v (List.mem_append_left _ l)
  exact m l v

theorem rectangle (nd : (four a U b M c O r N).Nodup) :
    Alternates {four a U b M c O r N}
      (pair (segment a U b) (segment c O r))
      (pair (segment b M c) (segment r N a)) := by
  have len : 3 ≤ (four a U b M c O r N).length := by simp [four]; omega
  have part := separate nd len (fun _ _ => four_steps nd) (by
    intro x y z g h
    exact Set.disjoint_left.mp (positions nd)
      (g.imp (start (L := a :: U)) (start (L := c :: O)))
      (h.imp (start (L := b :: M)) (start (L := r :: N))))
  constructor
  · intro x y
    rw [part.sides]
    simp only [pair,Along]
    tauto
  intro x y h k
  simp only [pair,Along] at h k
  apply part.apart (x := x) (y := y) <;> tauto

#print axioms pair
#print axioms swap_pair
#print axioms reverse_left
#print axioms reverse_right
#print axioms Alternates
#print axioms Alternates.flip
#print axioms separate
#print axioms cycle
#print axioms positions
#print axioms rectangle

end Strip
end GNRS.Depth
