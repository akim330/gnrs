module

public import Proofs.Combinatorics.GNRSTilesPlaced

/-!
# Restoring the annuli on all newly cut rims

The bare surgery fixes the new rim family r. Attach the residual
annuli at these indices, retaining the passive rim family. Every
edge in either stage is recorded on the enlarged drawing.
-/

@[expose] public section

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

theorem on_new (D : Surface S (Set.range (revise I f r)) m)
    (orders : Perimeters (revise I f r))
    (meet : ∀ j, S ∩ Y j = nodes (r j))
    (apart : ∀ i j, i ≠ j → Disjoint (Y i) (Y j))
    (rings : ∀ j, Ring (H j) (Y j) (l₀ j) (r j)) :
    ∃ B : Surface (S ∪ ⋃ j, Y j) (Set.range (revise I f l₀)) m,
      Retreat D B (incoming I n) (padded I Y) (padded I H) ∧
      ∀ x y, B.Edge x y ↔ D.Edge x y ∨ ∃ j, (H j).Adj x y := by
  have t : ∀ k ∈ incoming I n, S ∩ padded I Y k = nodes (revise I f r k) := by
    rintro _ ⟨i,rfl⟩
    rw [entry,value,meet]
  have q : ∀ i ∈ incoming I n, ∀ j ∈ incoming I n, i ≠ j →
      Disjoint (padded I Y i) (padded I Y j) := by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ ne
    rw [entry,entry]
    exact apart i j (fun e => ne (congrArg _ e))
  have b : ∀ k ∈ incoming I n, Ring (padded I H k) (padded I Y k)
      (revise I f l₀ k) (revise I f r k) := by
    rintro _ ⟨i,rfl⟩
    rw [entry,entry,value,value]
    exact rings i
  have ready := attach D orders (fun _ h => previous h) t q b
  rw [all_sites] at ready
  obtain ⟨B,c,e⟩ := ready
  exact ⟨B,c,fun x y => (e x y).trans (or_congr Iff.rfl all_edges)⟩

end Retreat
end GNRS.Tiles
