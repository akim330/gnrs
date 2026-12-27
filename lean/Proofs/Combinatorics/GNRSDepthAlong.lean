import Proofs.Combinatorics.GNRSDepthLayer

/-!
# Directed side counts along a path

A chain of m distinct vertices with at least one edge has exactly
2m minus two directed sides. We count the two orientations together
so the conclusion is preserved under either direction of gluing.
-/

noncomputable section
open scoped Classical
namespace GNRS.Depth
open SimpleGraph Vortex

universe u
variable {V : Type u}

open Disc List
variable {L M N A B C D U O : List V} {x y a b c r : V}


/-- Undirected consecutive positions of a path, with no closing side. -/
def Along (L : List V) (x y : V) := Step L x y ∨ Step L y x

def alongDarts (L : List V) := {p : V × V | Along L p.1 p.2}

namespace Along

theorem symm (h : Along L x y) : Along L y x := Or.symm h

theorem left (h : Along L x y) : x ∈ L := h.elim Step.left Step.right

theorem right (h : Along L x y) : y ∈ L := h.symm.left

theorem reverse (h : Along L x y) : Along L.reverse x y := Or.symm (h.imp Step.reverse Step.reverse)

theorem reverse_iff : Along L.reverse x y ↔ Along L x y :=
  ⟨fun h => by simpa using h.reverse,reverse⟩

theorem head : Step (a :: b :: L) x y ↔ x = a ∧ y = b ∨ Step (b :: L) x y := by
  constructor
  · rintro ⟨l,r,h⟩
    cases l with
    | nil =>
      simp only [List.nil_append,List.cons.injEq] at h
      exact .inl ⟨h.1.symm,h.2.1.symm⟩
    | cons z t => exact .inr ⟨t,r,(List.cons.inj h).2⟩
  rintro (⟨rfl,rfl⟩ | ⟨l,r,h⟩)
  · exact ⟨[],L,rfl⟩
  exact ⟨a :: l,r,congrArg (a :: ·) h⟩

theorem cons : alongDarts (a :: b :: L) = twins a b ∪ alongDarts (b :: L) := by
  ext ⟨x,y⟩
  simp only [alongDarts,twins,Set.mem_union,Set.mem_ofPred_eq,Along,head,Ends]
  grind

theorem disjoint (nd : (a :: b :: L).Nodup) : Disjoint (twins a b) (alongDarts (b :: L)) := by
  rw [Set.disjoint_left]
  rintro ⟨u,v⟩ (h : Ends a b u v) (k : Along (b :: L) u v)
  rcases h with ⟨rfl,_⟩ | ⟨rfl,_⟩
  · exact (List.nodup_cons.mp nd).1 k.left
  exact (List.nodup_cons.mp nd).1 k.right

theorem count [Finite V] (nd : L.Nodup) (ne : L ≠ []) :
    (alongDarts L).ncard + 2 = 2 * (nodes L).ncard := by
  rw [nodes_ncard nd]
  induction L with
  | nil => contradiction
  | cons a L ih =>
    cases L with
    | nil =>
      have empty : alongDarts [a] = ∅ := by
        apply Set.eq_empty_of_forall_notMem
        rintro ⟨x,y⟩ (⟨l,r,e⟩|⟨l,r,e⟩) <;> have := congrArg List.length e <;> simp at this <;> omega
      rw [empty,Set.ncard_empty]
      rfl
    | cons b L =>
      have diff : a ≠ b := fun e => (List.nodup_cons.mp nd).1 (by simp [e])
      have old := ih nd.of_cons (by simp)
      rw [cons,Set.ncard_union_eq (disjoint nd),twins_count diff,List.length_cons]
      omega

theorem incident (len : 2 ≤ L.length) (hx : x ∈ L) : ∃ y, Along L x y := by
  obtain ⟨l,r,rfl⟩ := List.append_of_mem hx
  cases r with
  | cons y s => exact ⟨y,.inl ⟨l,s,rfl⟩⟩
  | nil =>
    have h : l ≠ [] := by intro e; simp [e] at len
    refine ⟨l.getLast h,.inr ⟨l.dropLast,[],?_⟩⟩
    simpa using congrArg (· ++ [x]) (List.dropLast_append_getLast h).symm

#print axioms Along
#print axioms alongDarts
#print axioms symm
#print axioms left
#print axioms right
#print axioms reverse
#print axioms reverse_iff
#print axioms head
#print axioms cons
#print axioms disjoint
#print axioms count
#print axioms incident

end Along
end GNRS.Depth
