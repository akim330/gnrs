module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Walk.Counting
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.Lattice

/-!
# The GNRS theorem, stated with Mathlib alone

The definitions repeat those in `Proofs/Combinatorics/SignedPotential.lean`
and `Proofs/Combinatorics/GNRSProblem.lean`, under the same names.
The imports are the Mathlib modules those files use. With `import Mathlib`
Lean finds other, equal instances for `Disjoint` in `Minor`, and Comparator
compares definitions term by term.
-/

@[expose] public section

noncomputable section
open SimpleGraph

namespace GNRS.Signed

universe u

variable {V : Type u} {G : SimpleGraph V}

/-- Sum an oriented edge cost on a walk. -/
def cost (c : V → V → ℝ) : {x y : V} → G.Walk x y → ℝ
  | _, _, .nil => 0
  | x, _, @Walk.cons _ _ _ y _ _ p => c x y + cost c p

end GNRS.Signed

namespace GNRS.Problem

universe u v

variable {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A graph minor in the branch-set convention. Connected sets are nonempty. -/
def Minor (H : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  ∃ B : W → Set V,
    (∀ w, (G.induce (B w)).Connected) ∧
    (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
    ∀ i j, H.Adj i j → ∃ x ∈ B i, ∃ y ∈ B j, G.Adj x y

/-- Positive symmetric edge lengths. Values on nonedges are never used. -/
structure Lengths (G : SimpleGraph V) (l : V → V → ℝ) : Prop where
  pos : ∀ x y, G.Adj x y → 0 < l x y
  symm : ∀ x y, G.Adj x y → l x y = l y x

/-- Weighted shortest-path distance, used with connected graphs. -/
def distance (G : SimpleGraph V) (l : V → V → ℝ) (x y : V) : ℝ :=
  sInf (Set.range fun p : G.Walk x y => Signed.cost l p)

/-- An embedding into a finite-dimensional real ℓ₁ space with distortion `C`. -/
def Embeds (d : V → V → ℝ) (C : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (f : V → PiLp 1 (fun _ : ι => ℝ)),
    ∀ x y, d x y ≤ dist (f x) (f y) ∧ dist (f x) (f y) ≤ C * d x y

/-- The constant is chosen before the host graph and its edge lengths. -/
def Forbidding (H : SimpleGraph W) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ (V : Type u) [Fintype V] (G : SimpleGraph V),
    G.Connected → ¬ Minor H G →
    ∀ l : V → V → ℝ, Lengths G l → Embeds (distance G l) C

/-- The Gupta–Newman–Rabinovich–Sinclair conjecture in excluded-minor form. -/
def Conjecture : Prop :=
  ∀ (W : Type v) [Fintype W] (H : SimpleGraph W), Forbidding.{u,v} H

end GNRS.Problem

namespace GNRS

universe u v

theorem gnrs : Problem.Conjecture.{u,v} := by
  sorry

end GNRS
