module

public import Proofs.Combinatorics.GNRSFlatScreen
public import Proofs.Combinatorics.GNRSBendPairGrid

/-!
# Rectangular mesh and window parameters

The grid is represented by connected branch sets in the host graph.
We do not require a wall subdivision. We use one extra property, that
each cell is covered by four simple paths. It is obtained by choosing a
root in each original grid branch and joining it to one endpoint of each
of the at most four required grid edges. This protects against a large
number of jump endpoints landing in a single cell.
-/

@[expose] public section

namespace GNRS.Flat
open SimpleGraph Disc

variable {V ι : Type*} {G : SimpleGraph V} {w h p q : ℕ}

/-- A rectangular minor model with columns 0 through w−1, and rows 0
through h−1. The arguments of cell are column first, then row. -/
structure Mesh (G : SimpleGraph V) (w h : ℕ) where
  cell : ℕ → ℕ → Set V
  conn : ∀ ⦃x y⦄, x < w → y < h → (G.induce (cell x y)).Connected
  dis : ∀ ⦃x y u v⦄, x < w → y < h → u < w → v < h → x ≠ u ∨ y ≠ v →
    Disjoint (cell x y) (cell u v)
  hor : ∀ ⦃x y⦄, x+1 < w → y < h → Touch G (cell x y) (cell (x+1) y)
  ver : ∀ ⦃x y⦄, x < w → y+1 < h → Touch G (cell x y) (cell x (y+1))
  cover : ∀ ⦃x y⦄, x < w → y < h → ∃ L : Fin 4 → List V,
    (∀ i, (L i).IsChain G.Adj ∧ (L i).Nodup ∧ nodes (L i) ⊆ cell x y) ∧
    ∀ z ∈ cell x y, ∃ i, z ∈ L i

namespace Mesh

variable (M : Mesh G w h)

/-- All vertices that belong to the mesh. -/
def marks : Set V := {v | ∃ x < w, ∃ y < h, v ∈ M.cell x y}

theorem marked {x y} (hx : x < w) (hy : y < h) : M.cell x y ⊆ M.marks :=
  fun _ v => ⟨x,hx,y,hy,v⟩

/-- A mark has a unique pair of coordinates. -/
theorem unique {a x y u v} (hx : x < w) (hy : y < h) (hu : u < w) (hv : v < h)
    (first : a ∈ M.cell x y) (second : a ∈ M.cell u v) : x = u ∧ y = v := by
  by_contra! bad
  exact Set.disjoint_left.mp (M.dis hx hy hu hv (by grind)) first second

/-- Aligned cores are in a common inclusive band [a,b]. A jump
remaining in the wider band must skip at least one column. For a
jump farther above or below we will join pairs of far ends outside
the narrower working grid. -/
structure Aligned (W : Windows M.marks ι) (p a b : ℕ) : Prop where
  room_top : 4*p+2 ≤ a
  room_bot : b+4*p+2 < h
  height : ∀ ⦃i z x y⦄, z ∈ W.core i → x < w → y < h → z ∈ M.cell x y → a ≤ y ∧ y ≤ b
  spacing : ∀ ⦃i j z t x y u v⦄, i ≠ j → z ∈ W.core i → t ∈ W.core j →
    x < w → y < h → u < w → v < h → z ∈ M.cell x y → t ∈ M.cell u v →
      x+2 ≤ u ∨ u+2 ≤ x
  buffer : ∀ ⦃i z t x y u v⦄, z ∈ W.core i → t ∉ W.box i →
    x < w → y < h → u < w → v < h → z ∈ M.cell x y → t ∈ M.cell u v →
    a ≤ v+2*p+1 → v ≤ b+2*p+1 → x+2 ≤ u ∨ u+2 ≤ x

/-- Cost of a monotone or constant selection, allowing repetitions. -/
def sortCost (k : ℕ) := (k-1)*(k-1)*(k-1)+1

/-- Enough endpoints in a remote rectangle to obtain q successive
pairs linked through that rectangle. -/
def remoteCost (q : ℕ) := sortCost (sortCost (4*((2*q-1)*(2*q-1)+1)))

/-- First discard endpoints above and below the expanded band, then
apply interval packing to the remaining column intervals. -/
def jumpCost (p : ℕ) :=
  let q := Bend.PairGrid.needed p
  2*remoteCost q + q*(2*remoteCost q+1)

end Mesh
end GNRS.Flat
