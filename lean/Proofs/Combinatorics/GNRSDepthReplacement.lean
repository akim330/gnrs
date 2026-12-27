import Proofs.Combinatorics.GNRSDepthRenumber

/-!
# The local conditions for replacing open cells

A strip can consume portions of one or more societies. Only the
selected cells need to be accounted for. The old base remains in
place, every new cell is made of old selected vertices, and any
deleted vertices are explicitly charged to the new exceptional set.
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

namespace System
variable {n : ℕ} {s : Fin n} {Y : Set V} {M : Fin n → List V}
  {block : Fin n → Set V} {net : Fin n → SimpleGraph V}
  {B : Surface (S ∪ T) (Set.range M ∪ L '' Uᶜ) e}

/-- Replace the subfamily U by a surface enlargement T, additional
apices Y and the n new societies. No conditions on untouched cells
need to be checked in this local certificate. -/
structure Replacement (D : Surface S (Set.range L) d)
    (cell : Fin q → Set V) (vortex : Fin q → SimpleGraph V)
    (U : Set (Fin q)) (Y : Set V)
    (B : Surface (S ∪ T) (Set.range M ∪ L '' Uᶜ) e)
    (block : Fin n → Set V) (net : Fin n → SimpleGraph V) : Prop where
  inserted : T ⊆ selected cell U
  erased : Y ⊆ selected cell U
  sub : ∀ j, block j ⊆ selected cell U
  cover : selected cell U ⊆ unionCells (S ∪ T) block ∪ Y
  apart : ∀ i j, i ≠ j → Disjoint (block i) (block j)
  meet : ∀ j, (S ∪ T) ∩ block j = nodes (M j)
  orders : Perimeters M
  kept : ∀ x y, D.Edge x y → B.Edge x y
  edges : ∀ i ∈ U, ∀ x ∈ cell i \ Y, ∀ y ∈ cell i \ Y, (vortex i).Adj x y →
    B.Edge x y ∨ ∃ j, x ∈ block j ∧ y ∈ block j ∧ (net j).Adj x y

def anew (B : Surface (S ∪ T) (Set.range M ∪ L '' Uᶜ) e) :
    Surface (S ∪ T) (Set.range (revise U L M)) e :=
  B.reindex (range_eq U L M).symm

namespace Replacement
variable (h : Surface.System G Z D cell vortex)
  (w : Replacement D cell vortex U Y B block net)
include h w

theorem distinct :
    ∀ i j, i ≠ j → Disjoint (revise U cell block i) (revise U cell block j) := by
  intro i j ne
  obtain ⟨i|i,rfl⟩ := (index U n).surjective i <;>
    obtain ⟨j|j,rfl⟩ := (index U n).surjective j
  · rw [old,old]
    exact h.apart _ _ (fun f => ne (congrArg _ (congrArg Sum.inl (Subtype.ext f))))
  · rw [old,add]
    exact (h.passive (w.sub j) i i.property).symm
  · rw [add,old]
    exact h.passive (w.sub i) j j.property
  rw [add,add]
  exact w.apart _ _ (fun f => ne (congrArg _ (congrArg Sum.inr f)))

theorem overlap : ∀ i, (S ∪ T) ∩ revise U cell block i = nodes (revise U L M i) := by
  intro i
  obtain ⟨i|i,rfl⟩ := (index U n).surjective i
  · rw [old,old,Set.union_inter_distrib_right,h.meet,(h.passive w.inserted i i.property).inter_eq,
      Set.union_empty]
  rw [add,add]
  exact w.meet i

theorem boundaries : Perimeters (revise U L M) := by
  constructor
  · intro i
    obtain ⟨i|i,rfl⟩ := (index U n).surjective i
    · rw [old]
      exact h.orders.nd i
    rw [add]
    exact w.orders.nd i
  · intro i
    obtain ⟨i|i,rfl⟩ := (index U n).surjective i
    · rw [old]
      exact h.orders.long i
    rw [add]
    exact w.orders.long i
  intro i j x hx hy
  by_contra ne
  exact Set.disjoint_left.mp (w.distinct h i j ne)
    (((w.overlap h i).superset hx).2) (((w.overlap h j).superset hy).2)

#print axioms Replacement
#print axioms anew
#print axioms distinct
#print axioms overlap
#print axioms boundaries

end Replacement
end System
end Surface
end GNRS.Depth
