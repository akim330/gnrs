import Proofs.Combinatorics.GNRSTilesAttachAll
import Proofs.Combinatorics.GNRSTilesIndexedJoin

/-!
# Locating just the new holes after a surgery

The old complementary summand is untouched. Extend each piece
of data on a new hole by the bottom value on the old summand.
For rings only the values on new indices will be used.
-/

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph Disc Column Depth Depth.Surface Round Flat Steiner

universe u
variable {V : Type u} {G P E : SimpleGraph V} {L M N : List V}
  {S T Z K R C : Set V} {n d i j t : ℕ} {U : Channel P n d}
open Function
variable {q m : ℕ} {k l : Fin q} {f : Fin q → List V}
  {cell : Fin q → Set V} {net : Fin q → SimpleGraph V}
  {A : Surface S (Set.range f) m}
variable {r l₀ : Fin n → List V} {I : Set (Fin q)}
  {Y : Fin n → Set V} {H : Fin n → SimpleGraph V}
open Depth.Surface.System

namespace Retreat

/-- Index of a newly installed hole. -/
def placed (I : Set (Fin q)) (j : Fin n) := index I n (.inr j)

/-- All the newly installed holes. -/
def incoming (I : Set (Fin q)) (n : ℕ) := Set.range (placed I (n := n))

/-- Extend ring data by the empty set or the edgeless graph. -/
def padded {α : Type u} [Bot α] (I : Set (Fin q)) (h : Fin n → α) :=
  revise I (fun _ => ⊥) h

theorem value {α : Type u} {p : Fin q → α} {u₀ : Fin n → α} (j : Fin n) :
    revise I p u₀ (placed I j) = u₀ j := add j

theorem entry {α : Type u} [Bot α] {u₀ : Fin n → α} (j : Fin n) :
    padded I u₀ (placed I j) = u₀ j := add j

theorem used (j : Fin n) : placed I j ∈ incoming I n := Set.mem_range_self _

theorem unused (j : ↥Iᶜ) : index I n (.inl j) ∉ incoming I n := by
  rintro ⟨k,h⟩
  exact Sum.inr_ne_inl ((index I n).injective h)

theorem previous {j : Fin (q-I.ncard+n)} (h : j ∉ incoming I n) :
    revise I f l₀ j = revise I f r j := by
  obtain ⟨i|i,rfl⟩ := (index I n).surjective j
  · rw [Depth.Surface.System.old,Depth.Surface.System.old]
  exact (h (used i)).elim

theorem all_sites : (⋃ j ∈ incoming I n, padded I Y j) = ⋃ i, Y i := by
  ext x
  constructor
  · intro m
    obtain ⟨j,h⟩ := Set.mem_iUnion.mp m
    obtain ⟨⟨i,rfl⟩,u⟩ := Set.mem_iUnion.mp h
    exact Set.mem_iUnion.mpr ⟨i,by rwa [entry] at u⟩
  intro m
  obtain ⟨i,u⟩ := Set.mem_iUnion.mp m
  exact Set.mem_iUnion.mpr ⟨placed I i,Set.mem_iUnion.mpr ⟨used i,by rwa [entry]⟩⟩

theorem all_edges {x y : V} :
    (∃ j ∈ incoming I n, (padded I H j).Adj x y) ↔ ∃ i, (H i).Adj x y := by
  constructor
  · rintro ⟨_,⟨i,rfl⟩,h⟩
    exact ⟨i,by rwa [entry] at h⟩
  rintro ⟨i,h⟩
  exact ⟨placed I i,used i,by rwa [entry]⟩

#print axioms placed
#print axioms incoming
#print axioms padded
#print axioms value
#print axioms entry
#print axioms used
#print axioms unused
#print axioms previous
#print axioms all_sites
#print axioms all_edges

end Retreat
end GNRS.Tiles
