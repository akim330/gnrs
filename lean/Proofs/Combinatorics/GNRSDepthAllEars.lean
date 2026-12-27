import Proofs.Combinatorics.GNRSDepthStepHole

/-!
# Assembly of all cylindrical renditions

Processing one cell enlarges the marked surface, and does not
change the other cells. Iterate over the finite set of indices.
Every original edge within a cell either becomes an actual edge
of the surface or has both ends in the final bounded-depth part
of that same cell.
-/

noncomputable section
open scoped Classical
namespace GNRS.Depth
open SimpleGraph Vortex

universe u
variable {V : Type u}

open Relation Disc
variable {J K W : Type u} {P : J → V → V → Prop} {Q : K → V → V → Prop}
  {S T : Set V} {d e n : ℕ} {x y z t u v : V} {i j k : J}

variable {R : Set (List V)} {g q p : ℕ} {L : Fin q → List V} {η : V → W}

open Structure
variable {G : SimpleGraph V} {a k m : ℕ} {Z C : Set V}
  {A : Surface S (Set.range L) (g+q)} {cell : Fin q → Set V}
  {vortex : Fin q → SimpleGraph V}

namespace Surface
open Function
variable {D : Surface S (Set.range L) d} {U : Set (Fin q)} {i j : Fin q}

/-- The common output for all the openings. -/
structure Gathered (k : ℕ) (D : Surface S (Set.range L) d)
    (cell : Fin q → Set V) (vortex : Fin q → SimpleGraph V) where
  base : Set V
  rim : Fin q → List V
  rest : Fin q → Set V
  surf : Surface base (Set.range rim) d
  ready : Pending k surf rest vortex ∅
  old : S ⊆ base
  sub : ∀ i, rest i ⊆ cell i
  cover : unionCells base rest = unionCells S cell
  kept : ∀ x y, D.Edge x y → surf.Edge x y
  edges : ∀ i, ∀ x ∈ cell i, ∀ y ∈ cell i, (vortex i).Adj x y →
    surf.Edge x y ∨ x ∈ rest i ∧ y ∈ rest i

theorem Pending.gather [Finite V] (ps : Pending k D cell vortex U) :
    Nonempty (Gathered k D cell vortex) := by
  induction U, Set.toFinite U using Set.Finite.induction_on generalizing S L cell with
  | empty =>
    exact ⟨⟨S,L,cell,D,ps,Set.Subset.rfl,fun _ => Set.Subset.rfl,rfl,fun _ _ e => e,
      fun _ _ h _ m _ => .inr ⟨h,m⟩⟩⟩
  | @insert i U free _ ih =>
    obtain ⟨B⟩ := ps.process (Set.mem_insert i U)
    obtain ⟨E⟩ := ih (ps.after B free)
    refine ⟨⟨E.base,E.rim,E.rest,E.surf,E.ready,B.old.trans E.old,
      fun j => (E.sub j).trans (shrink B j),E.cover.trans (region B),
      fun x y e => E.kept x y (B.kept x y e),?_⟩⟩
    intro j x hx y hy e
    exact (preserve B j hx hy e).elim
      (fun m => .inl (E.kept _ _ m)) (fun h => E.edges j _ h.1 _ h.2 e)

theorem Pending.finished (ps : Pending k D cell vortex ∅) : Perimeters L := by
  refine ⟨fun i => (ps.done i (by simp)).1,fun i => (ps.done i (by simp)).2.1,?_⟩
  intro i j x hx hy
  by_contra ne
  exact Set.disjoint_left.mp (ps.apart i j ne)
    (((ps.meet i).superset hx).2) (((ps.meet j).superset hy).2)

theorem gather [Finite V] (D : Surface S (Set.range L) d)
    (apart : ∀ i j, i ≠ j → Disjoint (cell i) (cell j))
    (meet : ∀ i, S ∩ cell i = nodes (L i))
    (pieces : ∀ i, Ear.Rendition (vortex i) k (cell i) (L i)) :
    Nonempty (Gathered k D cell vortex) :=
  Pending.gather (U := Set.univ) ⟨apart,meet,fun i _ => pieces i,by simp⟩

#print axioms Gathered
#print axioms Pending.gather
#print axioms Pending.finished
#print axioms gather

end Surface
end GNRS.Depth
