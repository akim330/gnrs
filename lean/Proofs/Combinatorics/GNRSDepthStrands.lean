import Proofs.Combinatorics.GNRSDepthEarCenter

/-!
# Reading the alternating sides of a boundary

On a four-part cycle each directed side starts in exactly one
of the four half-open blocks. Ignoring orientations preserves
disjointness since a simple cycle of length at least three never
uses opposite darts of the same side.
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

def two (a : V) (U : List V) (b : V) (M : List V) := a :: (U ++ b :: M)

def four (a : V) (U : List V) (b : V) (M : List V)
    (c : V) (O : List V) (r : V) (N : List V) :=
  a :: (U ++ b :: (M ++ c :: (O ++ r :: N)))

theorem reverse : (segment a U b).reverse = segment b U.reverse a := by
  simp [segment]

theorem line_reverse :
    Along (segment a U.reverse b) x y ↔ Along (segment b U a) x y := by
  rw [← reverse,Along.reverse_iff]

theorem single : ¬ Step [a] x y := by
  rintro ⟨l,r,e⟩
  have := congrArg List.length e
  simp at this
  omega

theorem start (h : Step (L ++ [b]) x y) : x ∈ L := by
  induction L with
  | nil => exact (single h).elim
  | cons a L ih =>
    cases L with
    | nil =>
      rcases Along.head.mp h with ⟨rfl,_⟩|m
      · exact List.mem_cons_self
      exact (single m).elim
    | cons c M =>
      rcases Along.head.mp h with ⟨rfl,_⟩|m
      · exact List.mem_cons_self
      exact List.mem_cons_of_mem _ (ih m)

theorem split : Step (L ++ b :: M) x y ↔ Step (L ++ [b]) x y ∨ Step (b :: M) x y := by
  induction L with
  | nil => simp [single]
  | cons a L ih =>
    cases L with
    | nil => simp only [List.cons_append,List.nil_append,Along.head,single,or_false]
    | cons c N =>
      simp only [List.cons_append,Along.head] at ih ⊢
      tauto

theorem split_segment : Step (segment a (U ++ b :: M) c) x y ↔
    Step (segment a U b) x y ∨ Step (segment b M c) x y := by
  simpa [segment] using (split (L := a :: U) (b := b) (M := M ++ [c]) (x := x) (y := y))

theorem two_steps (nd : (two a U b M).Nodup) :
    Next (two a U b M) x y ↔ Step (segment a U b) x y ∨ Step (segment b M a) x y :=
  next_arcs nd

theorem four_steps (nd : (four a U b M c O r N).Nodup) :
    Next (four a U b M c O r N) x y ↔
      (Step (segment a U b) x y ∨ Step (segment c O r) x y) ∨
      (Step (segment b M c) x y ∨ Step (segment r N a) x y) := by
  have eq : four a U b M c O r N = two a (U ++ b :: M) c (O ++ r :: N) := by
    simp [four,two]
  rw [eq] at nd ⊢
  rw [two_steps nd,split_segment,split_segment]
  tauto

#print axioms two
#print axioms four
#print axioms reverse
#print axioms line_reverse
#print axioms single
#print axioms start
#print axioms split
#print axioms split_segment
#print axioms two_steps
#print axioms four_steps

end Strip
end GNRS.Depth
