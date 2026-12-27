module

public import Proofs.Combinatorics.GNRSTilesAttach

/-!
# Attaching an arbitrary finite family at once

Induct on the selected index set. The resulting drawing is
certified as a retreat, so a system computed on it can be
reinstalled on the original bare surface.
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
variable {g : Fin q → List V} {B : Surface T (Set.range g) m}
  {I : Set (Fin q)} {Y : Fin q → Set V} {H : Fin q → SimpleGraph V}

namespace Retreat

theorem attach (D : Surface S (Set.range f) m) (orders : Perimeters f)
    (same : ∀ k ∉ I, g k = f k)
    (meet : ∀ k ∈ I, S ∩ Y k = nodes (f k))
    (apart : ∀ k ∈ I, ∀ l ∈ I, k ≠ l → Disjoint (Y k) (Y l))
    (ring : ∀ k ∈ I, Ring (H k) (Y k) (g k) (f k)) :
    ∃ B : Surface (S ∪ ⋃ k ∈ I, Y k) (Set.range g) m,
      Retreat D B I Y H ∧ ∀ x y, B.Edge x y ↔ D.Edge x y ∨ ∃ k ∈ I, (H k).Adj x y := by
  have aux (J : Set (Fin q)) : J ⊆ I →
      ∃ B : Surface (baseAt S Y J) (Set.range (rimsAt f g J)) m,
        ∀ x y, B.Edge x y ↔ D.Edge x y ∨ ∃ k ∈ J, (H k).Adj x y := by
    induction J, Set.toFinite J using Set.Finite.induction_on with
    | empty =>
      intro _
      have init : rimsAt f g ∅ = f := by ext; simp [rimsAt]
      rw [init,show baseAt S Y ∅ = S by simp [baseAt]]
      exact ⟨D,by simp⟩
    | @insert k J free _ ih =>
      intro sub
      obtain ⟨live,prev⟩ := Set.insert_subset_iff.mp sub
      obtain ⟨B,b⟩ := ih prev
      obtain ⟨C,c⟩ := step (A := D) orders meet apart ring live prev free B
      refine ⟨C,?_⟩
      intro x y
      rw [c,b]
      simp only [Set.mem_insert_iff,or_and_right,exists_or,exists_eq_left]
      rw [or_assoc]
      exact or_congr Iff.rfl or_comm
  have done := aux I Set.Subset.rfl
  have eq : rimsAt f g I = g := by
    funext k
    by_cases h : k ∈ I
    · rw [rimsAt,ite_eq_left h]
    rw [rimsAt,ite_eq_right h,same k h]
  rw [eq] at done
  obtain ⟨B,h⟩ := done
  exact ⟨B,⟨orders,rfl,same,meet,apart,ring,fun x y => (h x y).mp⟩,h⟩
end Retreat
end GNRS.Tiles
