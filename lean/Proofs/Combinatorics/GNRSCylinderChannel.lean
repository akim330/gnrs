module

public import Proofs.Combinatorics.GNRSCylinderCycle

/-!
# A sequence of linked cyclic rows

There are d intervals between d+1 rims. A radial path from one
rim to the next has its ends in the two blocks of the same
column. A path may be a single edge. Paths in successive layers
may share the endpoint at their common block, or reach different
vertices of that block.
-/

@[expose] public section

noncomputable section
open scoped Classical
namespace GNRS.Flat
open SimpleGraph Disc Set List

variable {V : Type*} {n p d : ℕ} {G H : SimpleGraph V} {D K S C : Set V}
  {f : Fin p → V} {x y z : V} {i j k : Fin n} {r s : ℕ}

/-- Actual simple cycles and actual paths in a single graph. -/
structure Channel (G : SimpleGraph V) (n d : ℕ) where
  wheel : ℕ → Wheel G n
  start : ℕ → Fin n → V
  stop : ℕ → Fin n → V
  mid : ℕ → Fin n → List V
  apart : ∀ r ≤ d, ∀ s ≤ d, r ≠ s →
    Disjoint (nodes (wheel r).rim) (nodes (wheel s).rim)
  first : ∀ r < d, ∀ j, start r j ∈ (wheel r).block j
  last : ∀ r < d, ∀ j, stop r j ∈ (wheel (r+1)).block j
  path : ∀ r < d, ∀ j, Line G (start r j) (stop r j)
    (Depth.segment (start r j) (mid r j) (stop r j))
  clear : ∀ r < d, ∀ j, ∀ s ≤ d, Disjoint (nodes (mid r j)) (nodes (wheel s).rim)
  disjoint : ∀ r < d, ∀ s < d, ∀ i j, r ≠ s ∨ i ≠ j →
    Disjoint (nodes (mid r i)) (nodes (mid s j))


end GNRS.Flat
