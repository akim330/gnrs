import Proofs.Combinatorics.GNRSTilesActiveSlide

/-!
# Reinstalling several disjoint active rings

The enlarged surface has rims g. The bare surface has rims f.
At each chosen index the entire intervening annulus is returned
to its society, and only its actual edges enter the new net.
No renumbering or arbitrary choice of ordering is needed.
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
variable {g : Fin q → List V} {B : Surface T (Set.range g) m}
  {I : Set (Fin q)} {Y : Fin q → Set V} {H : Fin q → SimpleGraph V}

/-- A partial family of disjoint collars between two surfaces. -/
structure Retreat (A : Surface S (Set.range f) m) (B : Surface T (Set.range g) m)
    (I : Set (Fin q)) (Y : Fin q → Set V) (H : Fin q → SimpleGraph V) : Prop where
  orders : Perimeters f
  area : T = S ∪ ⋃ k ∈ I, Y k
  same : ∀ k ∉ I, g k = f k
  meet : ∀ k ∈ I, S ∩ Y k = nodes (f k)
  apart : ∀ k ∈ I, ∀ l ∈ I, k ≠ l → Disjoint (Y k) (Y l)
  ring : ∀ k ∈ I, Ring (H k) (Y k) (g k) (f k)
  edges : ∀ x y, B.Edge x y → A.Edge x y ∨ ∃ k ∈ I, (H k).Adj x y

namespace Retreat

/-- Only the selected cells change. -/
def cells (I : Set (Fin q)) (Y cell : Fin q → Set V) (k : Fin q) : Set V :=
  if k ∈ I then cell k ∪ Y k else cell k

/-- The two graphs may share rim edges. -/
def graphs (I : Set (Fin q)) (H : Fin q → SimpleGraph V)
    (cell : Fin q → Set V) (net : Fin q → SimpleGraph V) (k : Fin q) : SimpleGraph V :=
  if k ∈ I then internal (net k) (cell k) ⊔ H k else net k

theorem old (k : Fin q) : cell k ⊆ cells I Y cell k := by
  unfold cells
  split
  · exact Set.subset_union_left
  exact Set.Subset.rfl

theorem added (h : k ∈ I) : Y k ⊆ cells I Y cell k := by
  rw [cells,ite_eq_left h]
  exact Set.subset_union_right

variable (r : Retreat A B I Y H)
include r

theorem base : S ⊆ T := Set.subset_union_left.trans r.area.superset

theorem layer (h : k ∈ I) : Y k ⊆ T :=
  fun _ x => r.area.superset (.inr (Set.mem_iUnion.mpr ⟨_,Set.mem_iUnion.mpr ⟨h,x⟩⟩))

theorem region (cell : Fin q → Set V) :
    unionCells S (cells I Y cell) = unionCells T cell := by
  ext x
  constructor
  · rintro (u|⟨k,m⟩)
    · exact .inl (r.base u)
    by_cases h : k ∈ I
    · rw [cells,ite_eq_left h] at m
      exact m.elim (fun u => .inr ⟨k,u⟩) (fun v => .inl (r.layer h v))
    exact .inr ⟨k,by rwa [cells,ite_eq_right h] at m⟩
  rintro (u|⟨k,m⟩)
  · rcases r.area.subset u with v|v
    · exact .inl v
    obtain ⟨k,p⟩ := Set.mem_iUnion.mp v
    obtain ⟨h,m⟩ := Set.mem_iUnion.mp p
    exact .inr ⟨k,added h m⟩
  exact .inr ⟨k,old k m⟩

theorem supported (sup : Supported G (unionCells T cell ∪ Z)) :
    Supported G (unionCells S (cells I Y cell) ∪ Z) := by
  rwa [r.region]

#print axioms Retreat
#print axioms cells
#print axioms graphs
#print axioms old
#print axioms added
#print axioms base
#print axioms layer
#print axioms region
#print axioms supported

end Retreat
end GNRS.Tiles
