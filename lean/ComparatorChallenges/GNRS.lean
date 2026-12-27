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

There are two theorems. `GNRS.gnrs` is the conjecture for graphs excluding a fixed
minor, with positive edge lengths. `GNRS.Family.gnrs_family` is the form for proper
minor-closed families, with edge lengths of zero allowed.

The definitions repeat those in `Proofs/Combinatorics/SignedPotential.lean`,
`Proofs/Combinatorics/GNRSProblem.lean` and `Proofs/Combinatorics/GNRSFamily.lean`,
under the same names. Those in `GNRS.Family` are adapted from pull request 11491 of
google-deepmind/formal-conjectures (Apache 2.0, The Formal Conjectures Authors).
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

/-- The GNRS theorem. For every finite graph `H` there is a constant `C ≥ 1` such that
the shortest-path metric of every finite connected graph without an `H` minor, under all
positive edge lengths, embeds into a finite-dimensional real ℓ₁ space with distortion at
most `C`. -/
theorem gnrs : Problem.Conjecture.{u,v} := by
  sorry

end GNRS

namespace GNRS.Family

/-- The length of a walk: the sum of `len` over its steps, as in `Signed.cost`. -/
noncomputable def walkLength {V : Type*} {G : SimpleGraph V} (len : V → V → ℝ)
    {u v : V} (p : G.Walk u v) : ℝ :=
  Signed.cost len p

/-- Shortest-path distance: the infimum of the lengths of all walks from `u` to `v`.
It is used with connected graphs and nonnegative symmetric lengths. Distinct vertices
may be at distance zero. -/
noncomputable def weightedDist {V : Type*} (G : SimpleGraph V) (len : V → V → ℝ)
    (u v : V) : ℝ :=
  sInf {r | ∃ w : G.Walk u v, walkLength len w = r}

/-- `H` is a minor of `G`: the vertices of `H` have pairwise disjoint nonempty connected
branch sets in `G`, and `G` has an edge between the sets of any two adjacent vertices. -/
def IsMinor {V W : Type*} (H : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  ∃ branch : W → Set V,
    (∀ w, (branch w).Nonempty) ∧
      (∀ w, (G.induce (branch w)).Connected) ∧
        (∀ w₁ w₂, w₁ ≠ w₂ → Disjoint (branch w₁) (branch w₂)) ∧
          ∀ w₁ w₂, H.Adj w₁ w₂ →
            ∃ v₁ ∈ branch w₁, ∃ v₂ ∈ branch w₂, G.Adj v₁ v₂

/-- The ℓ₁ distance on a finite-dimensional real coordinate space. -/
def l1Dist {d : ℕ} (x y : Fin d → ℝ) : ℝ :=
  ∑ i, |x i - y i|

/-- A family of finite graphs, given as a set of graphs on `Fin n` for each `n`, is
minor-closed: it contains every minor of each of its members. Since isomorphic graphs
are minors of each other, it is also closed under isomorphism. -/
def MinorClosed (F : ∀ n, Set (SimpleGraph (Fin n))) : Prop :=
  ∀ ⦃m n : ℕ⦄ (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m)),
    G ∈ F n → IsMinor H G → H ∈ F m

/-- Some map into a finite-dimensional real ℓ₁ space has distortion at most `D` for
the shortest-path distance. Vertices at distance zero have the same image. -/
def HasL1Distortion {V : Type*} (G : SimpleGraph V) (len : V → V → ℝ) (D : ℝ) : Prop :=
  ∃ (d : ℕ) (f : V → Fin d → ℝ),
    ∀ u v, weightedDist G len u v ≤ l1Dist (f u) (f v) ∧
      l1Dist (f u) (f v) ≤ D * weightedDist G len u v

/-- The GNRS theorem for families, with edge lengths of zero allowed. For every proper
minor-closed family `F` of finite graphs there is one constant `D` such that the
shortest-path distance of every connected graph in `F`, under all nonnegative symmetric
lengths, embeds into a finite-dimensional real ℓ₁ space with distortion at most `D`.
The family is proper when it omits some finite graph. -/
theorem gnrs_family (F : ∀ n, Set (SimpleGraph (Fin n))) (hF : MinorClosed F)
    (hproper : ∃ m, ∃ H : SimpleGraph (Fin m), H ∉ F m) :
    ∃ D : ℝ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G ∈ F n → G.Connected →
      ∀ len : Fin n → Fin n → ℝ,
        (∀ u v, 0 ≤ len u v) → (∀ u v, len u v = len v u) →
          HasL1Distortion G len D := by
  sorry

end GNRS.Family
