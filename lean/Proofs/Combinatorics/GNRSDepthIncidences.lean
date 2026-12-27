import Proofs.Combinatorics.GNRSDepthTiles

/-!
# Flags of a polygon tiling

The data of a flag consist of an initial and a final endpoint
and the incident face. Moving to another endpoint, another face,
or another edge produces the three fixed-point-free involutions.
-/

noncomputable section
open scoped Classical
namespace GNRS.Depth
open SimpleGraph Vortex

universe u
variable {V : Type u}

variable {J A B : Type*} {G : SimpleGraph V}
open Relation

namespace Tiles
variable (T : Tiles G J)


/-- A directed edge and a face containing it. -/
@[ext]
structure Flag where
  tail : V
  head : V
  mark : J
  mem : T.side mark tail head

instance [Finite V] [Finite J] : Finite T.Flag :=
  Finite.of_injective (fun i : T.Flag => (i.tail,i.head,i.mark))
    (by intro i j h; simp only [Prod.mk.injEq] at h; exact Flag.ext h.1 h.2.1 h.2.2)

namespace Flag
variable {T} (i j : T.Flag)

/-- Keep the side, reverse the directed edge. -/
def across : T.Flag := ⟨i.head,i.tail,i.mark,T.symm i.mem⟩

/-- Change the incident face. -/
def change : T.Flag :=
  ⟨i.tail,i.head,(T.other i.mem).exists.choose,(T.other i.mem).exists.choose_spec.1⟩

/-- Keep the incident face and move to the other edge at this corner. -/
def around : T.Flag :=
  ⟨i.tail,(T.turn i.mem).exists.choose,i.mark,(T.turn i.mem).exists.choose_spec.1⟩

theorem mark_ne : i.change.mark ≠ i.mark := (T.other i.mem).exists.choose_spec.2

theorem head_ne : i.around.head ≠ i.head := (T.turn i.mem).exists.choose_spec.2

theorem same_tail (first : i.tail = j.tail) (last : i.head = j.head) :
    j = i ∨ j = i.change := by
  by_cases eq : j.mark = i.mark
  · exact .inl (Flag.ext first.symm last.symm eq)
  refine .inr (Flag.ext first.symm last.symm ?_)
  have m : T.side j.mark i.tail i.head := first ▸ last ▸ j.mem
  exact (T.other i.mem).unique ⟨m,eq⟩ ⟨i.change.mem,i.mark_ne⟩

theorem same_mark (first : i.tail = j.tail) (mark : i.mark = j.mark) :
    j = i ∨ j = i.around := by
  by_cases eq : j.head = i.head
  · exact .inl (Flag.ext first.symm eq mark.symm)
  refine .inr (Flag.ext first.symm ?_ mark.symm)
  have m : T.side i.mark i.tail j.head := first ▸ mark ▸ j.mem
  exact (T.turn i.mem).unique ⟨m,eq⟩ ⟨i.around.mem,i.head_ne⟩

theorem across_ne : i.across ≠ i := fun h => (T.edge i.mem).ne (congrArg head h)

theorem change_ne : i.change ≠ i := fun h => i.mark_ne (congrArg mark h)

theorem around_ne : i.around ≠ i := fun h => i.head_ne (congrArg head h)

theorem twice_across : i.across.across = i := rfl

theorem twice_change : i.change.change = i :=
  ((i.change.same_tail i rfl rfl).resolve_left i.change_ne.symm).symm

theorem twice_around : i.around.around = i :=
  ((i.around.same_mark i rfl rfl).resolve_left i.around_ne.symm).symm

theorem commute : i.change.across = i.across.change :=
  (i.across.same_tail i.change.across rfl rfl).resolve_left
    (fun e => by have h := congrArg mark e; exact i.mark_ne h)

#print axioms Flag
#print axioms across
#print axioms change
#print axioms around
#print axioms mark_ne
#print axioms head_ne
#print axioms same_tail
#print axioms same_mark
#print axioms across_ne
#print axioms change_ne
#print axioms around_ne
#print axioms twice_across
#print axioms twice_change
#print axioms twice_around
#print axioms commute

end Flag
end Tiles
end GNRS.Depth
